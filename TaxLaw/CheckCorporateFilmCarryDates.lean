import TaxLaw.CheckCorporatePredecessor
import TaxLaw.CarrierAllowances

namespace TaxLaw.CheckCorporate.FilmDates
open Lean StatutoryCheck
open California (Date)
open Incentives (grant)
open StateCreditLaw (Posting post)

inductive Relation where
  | holder | ownedByHolder | ownedByOwnersOfHolder
  | affiliatedCorporation | ownedByAffiliate | unrelated
  deriving Repr, ToJson, FromJson, DecidableEq

structure Participant where
  relationship : Relation
  openProgram4AllocationWithoutCertificate : Bool
  program4CertificateIssuedThisTaxYear : Bool
  deriving Repr, ToJson, FromJson

def involved (co : Bool) (x : Participant) :=
  let related := match x.relationship with
    | .unrelated => false
    | .affiliatedCorporation | .ownedByAffiliate => co
    | _ => true
  related && (x.openProgram4AllocationWithoutCertificate || x.program4CertificateIssuedThisTaxYear)

def Active (co : Bool) (x : Participant) :=
  (x.program4CertificateIssuedThisTaxYear ∨ x.openProgram4AllocationWithoutCertificate) ∧
  (x.relationship ∈ [Relation.holder,.ownedByHolder,.ownedByOwnersOfHolder] ∨
    (co ∧ x.relationship ∈ [Relation.affiliatedCorporation,.ownedByAffiliate]))

theorem statutory_relationship (co : Bool) (x : Participant) : involved co x ↔ Active co x := by
  cases h : x.relationship <;> simp [Active,involved,h] <;> grind

/-- A certificate used against income tax. Taxable periods include short years.
The transferred amount also includes irrevocably converted portions of earlier years. -/
structure Carry where
  origin : Date
  originStopExclusive : Date
  certificateDate : Date
  claimYearStart : Date
  elapsedTaxYears : Nat
  certifiedCents : Nat
  usedOrTransferredCents : Nat
  taxCapacityCents : Nat
  chargesAlreadyAgainstFiveMillionCents : Nat
  earlierCapExtensions : Nat
  studioCreditUnderK : Bool
  program4Participants : List Participant
  deriving Repr, ToJson, FromJson

def history (third : Bool) (q : Carry) :=
  let began := if third then 20200101 else 20160101
  let issued := if third then 20200701 else 20160701
  q.origin.valid && q.originStopExclusive.valid && q.certificateDate.valid &&
  salesYear q.claimYearStart && began ≤ q.origin.stamp && issued ≤ q.certificateDate.stamp &&
  q.origin.stamp ≤ q.certificateDate.stamp && q.certificateDate.stamp < q.originStopExclusive.stamp &&
  (!q.studioCreditUnderK || (third && 20220101 ≤ q.origin.stamp)) &&
  (if q.elapsedTaxYears == 0 then q.origin == q.claimYearStart
   else q.originStopExclusive.stamp ≤ q.claimYearStart.stamp) &&
  q.earlierCapExtensions ≤ q.elapsedTaxYears && q.usedOrTransferredCents ≤ q.certifiedCents &&
    q.chargesAlreadyAgainstFiveMillionCents ≤ 500000000

def participantsNeeded (q : Carry) :=
  !q.studioCreditUnderK && 10 ≤ q.elapsedTaxYears && q.elapsedTaxYears ≤ 15

def participationBar (co : Bool) (q : Carry) :=
  participantsNeeded q && !q.program4Participants.any (involved co)

def OrdinaryAgeTest (q : Carry) :=
  9 < q.elapsedTaxYears ∧ q.elapsedTaxYears < 16 ∧ ¬q.studioCreditUnderK

def Barred (co : Bool) (q : Carry) :=
  OrdinaryAgeTest q ∧ ¬∃ a ∈ q.program4Participants, Active co a

theorem ten_through_fifteen (q : Carry) : participantsNeeded q ↔ OrdinaryAgeTest q := by
  simp [participantsNeeded,OrdinaryAgeTest]
  grind

theorem barred_year (co : Bool) (q : Carry) : participationBar co q ↔ Barred co q := by
  simp [participationBar,Barred,ten_through_fifteen,←statutory_relationship]

def Posts (unused limit years age : Nat) (v : Posting) :=
  v.used + v.carried + v.expired = unused ∧
  v.used = (if age ≤ years then min unused limit else 0) ∧
  (age < years → v.expired = 0) ∧ (age ≥ years → v.carried = 0)

theorem post_balance (unused limit years age : Nat) (v : Posting) :
    post (grant unused (some years)) limit age = v ↔ Posts unused limit years age v := by
  cases v
  simp [post,grant,Posts]
  grind

structure Account where
  baseDuration : Nat
  activeParticipantRequired : Bool
  deniedForNoParticipant : Bool
  blockedOnlyByCapCents : Nat
  lastCarryPeriodAfterCap : Nat
  current : Posting
  deriving Repr, ToJson, DecidableEq

def account (co : Bool) (q : Carry) :=
  let base := if q.studioCreditUnderK then 9 else 15
  let endAge := base + q.earlierCapExtensions
  let balance := q.certifiedCents - q.usedOrTransferredCents
  let barred := participationBar co q
  let possible := if barred || endAge < q.elapsedTaxYears then 0 else min balance q.taxCapacityCents
  let room := 500000000 - q.chargesAlreadyAgainstFiveMillionCents
  let denied := possible - room
  let last := endAge + (if denied > 0 then 1 else 0)
  Account.mk base (participantsNeeded q) barred denied last
    (post (grant balance (some last)) (min room possible) q.elapsedTaxYears)

def Balance (co : Bool) (q : Carry) (v : Account) :=
  let n := q.certifiedCents - q.usedOrTransferredCents
  let old := v.baseDuration + q.earlierCapExtensions
  let room := 500000000 - q.chargesAlreadyAgainstFiveMillionCents
  let eligible := if v.deniedForNoParticipant || old < q.elapsedTaxYears then 0 else min n q.taxCapacityCents
  v.baseDuration = (if q.studioCreditUnderK then 9 else 15) ∧
    (v.activeParticipantRequired ↔ OrdinaryAgeTest q) ∧
    (v.deniedForNoParticipant ↔ Barred co q) ∧
    v.blockedOnlyByCapCents + min room eligible = eligible ∧
    v.lastCarryPeriodAfterCap = old + (if v.blockedOnlyByCapCents > 0 then 1 else 0) ∧
    Posts n (min room eligible) v.lastCarryPeriodAfterCap q.elapsedTaxYears v.current

theorem certificate_balance (co : Bool) (q : Carry) (v : Account) :
    account co q = v ↔ Balance co q v := by
  have excess (n room d : Nat) : d + min room n = n ↔ d = n - room := by omega
  simp only [Balance,←post_balance,excess,←ten_through_fifteen,←barred_year]
  constructor
  · rintro rfl
    exact ⟨rfl,Iff.rfl,Iff.rfl,rfl,rfl,rfl⟩
  · cases v with
    | mk base required barred denied last current =>
      dsimp only
      rintro ⟨lb,r,b,n,span,eq⟩
      have hh : required = participantsNeeded q := Bool.eq_iff_iff.mpr r
      have bb : barred = participationBar co q := Bool.eq_iff_iff.mpr b
      simp only [account,Account.mk.injEq]
      refine ⟨lb.symm,hh.symm,bb.symm,?_,?_,?_⟩
      · rw [←lb, ←bb]; exact n.symm
      · rw [←lb, ←bb, ←n]; exact span.symm
      · rw [←lb, ←bb, ←n, ←span]; exact eq

/-- No automatic extrapolation of the participation test beyond year 15. -/
def clearExtension (q : Carry) :=
  q.studioCreditUnderK || q.elapsedTaxYears ≤ 15 || q.elapsedTaxYears > 15+q.earlierCapExtensions

def records := "核实 CFC 原始证书、首个获准税年、2025 税年、处分记录及抵免上限余额"
def extended := "核实逾 15 年而有其他法定顺延时的参与资格"

def evaluate (third co : Bool) (q : Carry) :=
  requireFacts (history third q) records <|
    requireFacts (clearExtension q) extended (assess true (participantsNeeded q) (account co q))

def CarryLaw (third co : Bool) (q : Carry) (y : Outcome Account) :=
  Supported (history third q) records
    (Supported (q.studioCreditUnderK ∨ q.elapsedTaxYears < 16 ∨ 15+q.earlierCapExtensions < q.elapsedTaxYears)
      extended (Determination True (OrdinaryAgeTest q) (Balance co q) y) y) y

theorem carry_agrees (third co : Bool) (q : Carry) (y : Outcome Account) :
    evaluate third co q = y ↔ CarryLaw third co q y := by
  apply supported Iff.rfl
  apply supported
  · simp [clearExtension]
    grind
  exact determines (by simp) (ten_through_fifteen q) (certificate_balance co q) y

def issued (third : Bool) : Carry :=
  let start := if third then 2020 else 2016
  ⟨⟨start,1,1⟩,⟨start+1,1,1⟩,⟨start,7,1⟩,⟨2025,1,1⟩,2025-start,800000,200000,
    250000,499800000,0,false,[]⟩

def regular (third co : Bool) := rule
  (CarryLaw third co) (evaluate third co) (carry_agrees third co) (issued third)

theorem short_year_and_affiliate :
    let lot := {issued false with elapsedTaxYears := 10, program4Participants := [⟨.affiliatedCorporation,true,false⟩]}
    (account true lot).current = ⟨200000,400000,0⟩ ∧
    (account true lot).lastCarryPeriodAfterCap = 16 ∧
    (account false lot).current = ⟨0,600000,0⟩ ∧
    (account false lot).lastCarryPeriodAfterCap = 15 ∧
    (account false {lot with elapsedTaxYears := 15}).current = ⟨0,0,600000⟩ ∧
    (account true {issued true with studioCreditUnderK := true}).baseDuration = 9 := by
  decide +kernel
end TaxLaw.CheckCorporate.FilmDates
