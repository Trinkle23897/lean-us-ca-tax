import TaxLaw.CheckCaliforniaStormTransfer

namespace TaxLaw.CheckCalifornia
open Lean California StatutoryCheck StateProcedureLaw

structure FinalRollLoss where
  entry : DisasterRevenueEntry
  supplementalDeferralClaimedUnder191 : Bool
  deriving Repr, ToJson, FromJson

structure AnnualRecovery where
  county : DisasterCountyRecord
  allocationSection : String
  receivedOn : Date
  allocatedCents : Nat
  losses : List FinalRollLoss
  remittedToControllerCents : Nat
  additionalFromControllerCents : Nat
  deriving Repr, ToJson, FromJson

def correspondingAdvance (a : LocalRelief) (supplement : Bool) : String :=
  match a with
  | .earthquake1989 => "197.4"
  | .storms1986 => if supplement then "184" else "183"
  | .ordinary => "194.4"

def legacyRevenue (a : LocalRelief) (supplement : Bool) (d : DeclaredDisaster) (e : FinalRollLoss) : Nat :=
  let r := e.entry
  let p := r.property
  let fits := match a with
    | .ordinary => false
    | .earthquake1989 => r.fiscalStart == 1989 && qualifiesAsDisasterParcel true d p
    | .storms1986 => r.fiscalStart == 1985 && (!supplement || e.supplementalDeferralClaimedUnder191) &&
        p.causedByDisaster && p.lastDamaged.valid && p.lastDamaged.year == 1986 && p.lastDamaged.month == 2
  if fits && r.reassessed170 && p.county == d.county && (!supplement || r.roll == .supplemental)
    then r.actualCents else 0

def reimbursedDamage (a : LocalRelief) (s : Bool) (d : DeclaredDisaster) (e : FinalRollLoss) (n : Nat) : Prop :=
  let r := e.entry
  let p := r.property
  let inPeriod := (a = .earthquake1989 ∧ entitledProperty true false d p ∧ r.fiscalStart = 1989) ∨
    (a = .storms1986 ∧ p.lastDamaged.valid ∧ p.lastDamaged.month = 2 ∧ p.lastDamaged.year = 1986 ∧
       r.fiscalStart = 1985 ∧ p.causedByDisaster ∧ (s → e.supplementalDeferralClaimedUnder191))
  let allowed := inPeriod ∧ (s → r.roll = .supplemental) ∧ d.county = p.county ∧ r.reassessed170
  (allowed ∧ n = r.actualCents) ∨ (¬allowed ∧ n = 0)

theorem legacyRevenue_agrees (a : LocalRelief) (s : Bool) (d : DeclaredDisaster) (e : FinalRollLoss) (n : Nat) :
    legacyRevenue a s d e = n ↔ reimbursedDamage a s d e n := by
  have h := asset_agrees true false d e.entry.property
  rw [←baseAsset] at h
  cases a <;> cases s <;> simp [legacyRevenue,reimbursedDamage] <;> grind

def repaymentDate (a : LocalRelief) (received : Date) : Date :=
  match a with
  | .ordinary => Parcel.following 4 30 12 31 received
  | .earthquake1989 => ⟨1990,12,31⟩
  | .storms1986 => ⟨1986,12,31⟩

def settlementDay (a : LocalRelief) (received due : Date) : Prop :=
  let april : Date := ⟨received.year,4,30⟩
  let december : Date := ⟨received.year,12,31⟩
  (a = .earthquake1989 ∧ due = ⟨1990,12,31⟩) ∨ (a = .storms1986 ∧ due = ⟨1986,12,31⟩) ∨
  (a = .ordinary ∧
    ((received.stamp < april.stamp ∧ due = april) ∨
     (april.stamp ≤ received.stamp ∧ received.stamp < december.stamp ∧ due = december) ∨
     (received.stamp ≥ december.stamp ∧ due = ⟨received.year+1,4,30⟩)))

theorem settlementDay_agrees (a : LocalRelief) (received due : Date) :
    repaymentDate a received = due ↔ settlementDay a received due := by
  cases a <;> simp [repaymentDate,settlementDay,Parcel.following,Date.stamp] <;> grind

structure RepaymentAmounts where
  countyComputeAndRemitBy : Date
  allocatedLessQualifyingCountyLoss : Int
  remainingToControllerForGeneralFund : Nat
  remainingSupplementToCounty : Nat
  deriving Repr, ToJson, DecidableEq

def repayRun (a : LocalRelief) (s : Bool) (x : AnnualRecovery) : Outcome RepaymentAmounts :=
  let losses := (x.losses.map (legacyRevenue a s x.county.disaster)).sum
  let balance := (x.allocatedCents : Int) - losses
  let supplement := a == .earthquake1989 || (a == .storms1986 && !s)
  recordWhen (x.allocationSection == correspondingAdvance a s && aidRegion a x.county s)
    x.receivedOn.valid "Date the county received the allocation"
    ⟨repaymentDate a x.receivedOn,balance,
     balance.toNat-x.remittedToControllerCents, if supplement then (-balance).toNat-x.additionalFromControllerCents else 0⟩

def repayLaw (a : LocalRelief) (s : Bool) (x : AnnualRecovery) : Outcome RepaymentAmounts → Prop :=
  let sectionId := correspondingAdvance a s
  let further := ¬(a = .ordinary ∨ (a = .storms1986 ∧ s))
  recordLaw (entitledArea a x.county s ∧ x.allocationSection = sectionId)
    x.receivedOn.valid "Date the county received the allocation" fun r =>
    settlementDay a x.receivedOn r.countyComputeAndRemitBy ∧
    ∃ n, creditedEntries (reimbursedDamage a s x.county.disaster) x.losses n ∧
      r.allocatedLessQualifyingCountyLoss + n = x.allocatedCents ∧
      r.remainingToControllerForGeneralFund = x.allocatedCents - (n+x.remittedToControllerCents) ∧
      (further → r.remainingSupplementToCounty = n-(x.allocatedCents + x.additionalFromControllerCents)) ∧
      (¬further → r.remainingSupplementToCounty = 0)

theorem repay_agrees (a : LocalRelief) (s : Bool) (x : AnnualRecovery) (y : Outcome RepaymentAmounts) :
    repayRun a s x = y ↔ repayLaw a s x y := by
  apply record_agrees
  · simp [aidRegion_agrees]; grind
  · rfl
  · rintro ⟨d,b,n,m⟩
    simp only [RepaymentAmounts.mk.injEq,←settlementDay_agrees,←sumEntries_agree (legacyRevenue_agrees a s x.county.disaster)]
    cases a <;> cases s <;> simp <;> grind

def countyBalance (a : LocalRelief) (sup : Bool) : AnnualRecovery :=
  let r := propertyStatement a
  let receipt : Date := match a with
    | .storms1986 => ⟨1986,6,20⟩ | .earthquake1989 => ⟨1990,2,20⟩ | .ordinary => ⟨2025,6,20⟩
  let roll := if sup then DisasterRevenueRoll.supplemental else .regularSecured
  ⟨countyBenefitCase a,correspondingAdvance a sup, receipt, 4000,
    [⟨⟨r.claim.property,r.fiscalYearStart,true,true,roll,.other,4000,5500⟩,sup⟩],0,0⟩

def countyRepayment (a : LocalRelief) (sup : Bool) : Rule :=
  rule (repayLaw a sup) (repayRun a sup) (repay_agrees a sup) (countyBalance a sup)

theorem no_top_up_under_187_5 :
    repayRun .storms1986 true (countyBalance .storms1986 true) = .ordinary ⟨⟨1986,12,31⟩,-1500,0,0⟩ ∧
    repayRun .storms1986 false (countyBalance .storms1986 false) = .ordinary ⟨⟨1986,12,31⟩,-1500,0,1500⟩ ∧
    repayRun .ordinary false (countyBalance .ordinary false) = .ordinary ⟨⟨2025,12,31⟩,4000,4000,0⟩ := by
  decide +kernel

inductive CountyFiscalAct where
  | fundsAllocatedToCounty | repaymentByCounty | claimGuidelines | other
  deriving Repr, ToJson, FromJson, DecidableEq

structure CountyOversight where
  disasterReliefProgram : LocalRelief
  act : CountyFiscalAct
  deriving Repr, ToJson, FromJson

inductive CountyOfficerDuty where
  | subjectToControllerReviewAndAudit
  | financeMustIssueGuidelinesWithClaimReview (jointlyWithController exemptFromOAL : Bool)
  deriving Repr, ToJson, DecidableEq

def fiscalOversight (a : LocalRelief) (guidelines : Bool) (x : CountyOversight) : Outcome CountyOfficerDuty :=
  let act := if guidelines then x.act == .claimGuidelines
    else x.act == .fundsAllocatedToCounty || x.act == .repaymentByCounty
  ordinaryWhen (x.disasterReliefProgram == a && act)
    (if guidelines then .financeMustIssueGuidelinesWithClaimReview (a == .storms1986) (a != .ordinary)
     else .subjectToControllerReviewAndAudit)

def fiscalOversightLaw (a : LocalRelief) (guidelines : Bool) (x : CountyOversight) : Outcome CountyOfficerDuty → Prop :=
  effectLaw (a = x.disasterReliefProgram ∧
    ((x.act = .claimGuidelines ∧ guidelines) ∨ (¬guidelines ∧
      x.act ∈ [CountyFiscalAct.repaymentByCounty,.fundsAllocatedToCounty]))) fun d =>
    match d with
    | .subjectToControllerReviewAndAudit => ¬guidelines
    | .financeMustIssueGuidelinesWithClaimReview coSign exempt =>
      guidelines ∧ (coSign ↔ a = .storms1986) ∧ (exempt ↔ a = .earthquake1989 ∨ a = .storms1986)

theorem fiscalOversight_agrees (a : LocalRelief) (g : Bool) (x : CountyOversight) (y : Outcome CountyOfficerDuty) :
    fiscalOversight a g x = y ↔ fiscalOversightLaw a g x y := by
  apply effect_agrees
  · cases g <;> simp <;> grind
  · intro r
    cases g <;> cases a <;> cases r <;> simp <;> grind

def countyOversight (a : LocalRelief) (g : Bool) : Rule :=
  rule (fiscalOversightLaw a g) (fiscalOversight a g) (fiscalOversight_agrees a g)
    ⟨a,if g then .claimGuidelines else .repaymentByCounty⟩

end TaxLaw.CheckCalifornia
