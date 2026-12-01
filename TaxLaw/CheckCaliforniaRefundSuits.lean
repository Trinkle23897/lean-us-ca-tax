import TaxLaw.CheckCaliforniaAuditWork
import TaxLaw.CheckCaliforniaStanding
import TaxLaw.CheckCaliforniaCalendarPowers

namespace TaxLaw.CheckCalifornia
open Lean California StatutoryCheck

inductive RefundOrigin where
  | thisChaptersArticle1 | thisChaptersArticle2 | thisChaptersOtherArticle
  | insuranceChapter7Article2 | anotherChapterOfThisPart
  deriving Repr, DecidableEq, ToJson, FromJson

def allowedOrigin (p : Account) (o : RefundOrigin) : Bool :=
  if [Account.sales,.timber,.emergencyPhone,.energy].contains p then o == .thisChaptersArticle1
  else if p == .insurance then o == .insuranceChapter7Article2
  else if p == .motorFuel then o == .thisChaptersArticle1 || o == .thisChaptersArticle2
  else if p == .storage then o != .insuranceChapter7Article2 && o != .anotherChapterOfThisPart
  else o != .insuranceChapter7Article2

def originRequirement (p : Account) (o : RefundOrigin) : Prop :=
  (p ∈ [Account.sales,.timber,.energy,.emergencyPhone] → o = .thisChaptersArticle1) ∧
  (p = .insurance ↔ o = .insuranceChapter7Article2) ∧
  (p = .motorFuel → o = .thisChaptersArticle1 ∨ o = .thisChaptersArticle2) ∧
  (p = .storage → o ≠ .anotherChapterOfThisPart)

theorem origin_agrees (p : Account) (o : RefundOrigin) : allowedOrigin p o = true ↔ originRequirement p o := by
  simp [allowedOrigin,originRequirement]; grind

def refundAuthority (p : Account) (o : RefundOrigin) : DefendantAuthority :=
  if p == .motorFuel && o == .thisChaptersArticle1 then .controller else .taxAgency

structure SuitClaim where
  paymentRecord : Nat
  form : WrittenClaim
  article : RefundOrigin
  addressedTo : DefendantAuthority
  /-- Effective filing date after any statutory rule deeming a claim filed. -/
  filed : Option Date
  /-- Effective last day to lodge this particular administrative claim.
      None signifies no applicable last day. -/
  lastClaimDay : Option Date
  furtherRequiredParticulars : List String
  particularsIncluded : List String
  individualGrounds : List String
  deriving Repr, ToJson, FromJson

def claimPrecedes (c : SuitClaim) (asOf : Date) : Bool :=
  c.filed.any fun d => d.stamp ≤ asOf.stamp && c.lastClaimDay.all (fun limit => d.stamp ≤ limit.stamp)

def deposited (c : SuitClaim) (asOf : Date) : Prop :=
  ∃ d, c.filed = some d ∧ d.stamp ≤ asOf.stamp ∧
    ∀ limit, c.lastClaimDay = some limit → d.stamp ≤ limit.stamp

theorem claimPrecedes_agrees (c : SuitClaim) (d : Date) : claimPrecedes c d = true ↔ deposited c d := by
  unfold claimPrecedes deposited
  cases c.filed <;> cases c.lastClaimDay <;> simp

def refundPaper (p : Account) (c : SuitClaim) (d : Date) : Bool :=
  allowedOrigin p c.article && c.addressedTo == refundAuthority p c.article &&
    claimRun p c.form == .ordinary .meetsThisSectionsForm && claimPrecedes c d &&
    c.individualGrounds.any (fun s => !s.toList.all Char.isWhitespace) && includesAll c.particularsIncluded c.furtherRequiredParticulars

def administrativeClaim (p : Account) (c : SuitClaim) (d : Date) : Prop :=
  deposited c d ∧ (∃ s ∈ c.individualGrounds, s.toList.all Char.isWhitespace = false) ∧ (∀ s ∈ c.furtherRequiredParticulars, s ∈ c.particularsIncluded) ∧
    claimLaw p c.form (.ordinary .meetsThisSectionsForm) ∧
    c.addressedTo = refundAuthority p c.article ∧ originRequirement p c.article

theorem refundPaper_agrees (p : Account) (c : SuitClaim) (d : Date) :
    refundPaper p c d = true ↔ administrativeClaim p c d := by
  simp [refundPaper, administrativeClaim, includesAll_iff,claimPrecedes_agrees,origin_agrees,claim_agrees]; grind

def claimDates (c : SuitClaim) := c.filed.all Date.valid && c.lastClaimDay.all Date.valid

def validDocket (c : SuitClaim) : Prop :=
  ∀ d, c.filed = some d ∨ c.lastClaimDay = some d → d.valid

theorem claimDates_agrees (c : SuitClaim) : claimDates c = true ↔ validDocket c := by
  unfold claimDates validDocket
  cases c.filed <;> cases c.lastClaimDay <;> simp <;> grind

structure CourtRecovery where
  account : Account
  seeksRecoveryInCourt : Bool
  allegesIllegalOrErroneousCollection : Bool
  allegesIllegalOrErroneousDetermination : Bool
  allegesIllegalOrErroneousAssessment : Bool
  amountPaidOrCollected : Bool
  recoverPayment : Nat
  claim : SuitClaim
  asOf : Date
  deriving Repr, ToJson, FromJson

def subjectToClaim (p : Account) (x : CourtRecovery) : Bool :=
  if p == .motorFuel then x.amountPaidOrCollected
  else if [Account.cigarettes,.sales,.timber,.energy,.emergencyPhone].contains p then
    x.allegesIllegalOrErroneousCollection || x.allegesIllegalOrErroneousDetermination
  else x.allegesIllegalOrErroneousCollection || x.allegesIllegalOrErroneousAssessment

def requiresClaim (p : Account) (x : CourtRecovery) : Prop :=
  let determination := p ∈ [Account.cigarettes,.energy,.emergencyPhone,.sales,.timber]
  (p = .motorFuel ∧ x.amountPaidOrCollected) ∨
    (p ≠ .motorFuel ∧ (x.allegesIllegalOrErroneousCollection ∨
      (determination ∧ x.allegesIllegalOrErroneousDetermination) ∨
      (¬determination ∧ x.allegesIllegalOrErroneousAssessment)))

structure CourtAccess where
  barredForWantOfAdministrativeClaim : Bool
  deriving Repr, DecidableEq, ToJson

def accessRun (p : Account) (x : CourtRecovery) : Outcome CourtAccess :=
  recordWhen (p == x.account && x.asOf.year == 2025 && x.seeksRecoveryInCourt && subjectToClaim p x)
    (claimDates x.claim && x.asOf.valid) "Claim and litigation dates" ⟨x.recoverPayment != x.claim.paymentRecord || !refundPaper p x.claim x.asOf⟩

def accessLaw (p : Account) (x : CourtRecovery) : Outcome CourtAccess → Prop :=
  recordLaw (x.seeksRecoveryInCourt ∧ x.account = p ∧ x.asOf.year = 2025 ∧ requiresClaim p x)
    (x.asOf.valid ∧ validDocket x.claim) "Claim and litigation dates" fun r =>
      r.barredForWantOfAdministrativeClaim ↔ ¬(x.claim.paymentRecord = x.recoverPayment ∧ administrativeClaim p x.claim x.asOf)

theorem access_agrees (p : Account) (x : CourtRecovery) (y : Outcome CourtAccess) :
    accessRun p x = y ↔ accessLaw p x y := by
  apply record_agrees
  · simp [subjectToClaim,requiresClaim]; grind
  · simp [claimDates_agrees,and_comm]
  · rintro ⟨a⟩
    rw [CourtAccess.mk.injEq,bool_equivalence _ a,← refundPaper_agrees]
    simp; grind

def sampleSuitClaim (p : Account) : SuitClaim :=
  let o := if p == .insurance then .insuranceChapter7Article2
    else if p == .motorFuel || p == .diesel then .thisChaptersArticle2 else .thisChaptersArticle1
  ⟨42,⟨p,.taxRefund,true,true,.claimant,[]⟩,o,refundAuthority p o,
    some ⟨2025,1,10⟩,some ⟨2025,6,30⟩,[],[],["duplicate payment"]⟩

def courtAccess (p : Account) : Rule :=
  rule (accessLaw p) (accessRun p) (access_agrees p)
    ⟨p,true,true,false,false,true,42,sampleSuitClaim p,⟨2025,10,20⟩⟩

theorem separate_motor_fuel_addressees :
    let c := sampleSuitClaim .motorFuel
    refundPaper .motorFuel c ⟨2025,4,15⟩ = true ∧
    refundPaper .motorFuel {c with article := .thisChaptersArticle1} ⟨2025,4,15⟩ = false ∧
    refundPaper .motorFuel {c with filed := none} ⟨2025,4,15⟩ = false := by decide +kernel

theorem refund_claim_must_concern_this_payment :
    accessRun .motorFuel ⟨.motorFuel,true,true,false,false,true,41,
      sampleSuitClaim .motorFuel,⟨2025,4,15⟩⟩ = .ordinary ⟨true⟩ := by decide +kernel

end TaxLaw.CheckCalifornia
