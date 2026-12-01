import TaxLaw.CheckCorporateCaliforniaCharge

namespace TaxLaw.CheckCorporate
open Lean StatutoryCheck

open California (Date)

structure CaliforniaResumption where
  resumedOn : Date
  endOfCessationYear : Date
  endOfImmediatelyFollowingYear : Date
  dissolvedOrWithdrewInCessationYear : Bool
  subjectToChapter3SinceCessation : Bool
  returnDue : Date
  paidByDeadlineMillionths : Nat
  allowableCreditsMillionths : Nat
  deriving Repr, ToJson, FromJson

structure CaliforniaRevival where
  suspendedOrForfeitedUnder23301On : Date
  revivedOn : Date
  retroactivelyRestoredForFTBError : Bool
  deriving Repr, ToJson, FromJson

inductive CorporateRenewal where
  | trading (facts : CaliforniaResumption)
  | status (facts : CaliforniaRevival)
  deriving Repr, ToJson, FromJson

structure NewContact where
  annual : CaliforniaYear
  event : CorporateRenewal
  deriving Repr, ToJson, FromJson

def returnRecords (x : NewContact) :=
  taxRecords x.annual &&
  match x.event with
  | .trading r => r.endOfCessationYear.valid && r.endOfImmediatelyFollowingYear.valid &&
    r.endOfCessationYear.stamp < r.endOfImmediatelyFollowingYear.stamp &&
    r.resumedOn.valid && r.returnDue.valid
  | .status r => r.suspendedOrForfeitedUnder23301On.valid && r.revivedOn.valid

def returnsToState (revival : Bool) (x : NewContact) :=
  let y := x.annual
  y.minimum.classification == .corporation && !shortDormant y.minimum.contact &&
    match x.event with
    | .trading r => !revival && !r.dissolvedOrWithdrewInCessationYear &&
      !r.subjectToChapter3SinceCessation && openingBasis y != .chapter3 &&
      doing y.minimum.contact && y.minimum.contact.year.contains r.resumedOn &&
      r.resumedOn.stamp > r.endOfImmediatelyFollowingYear.stamp
    | .status r => revival && !r.retroactivelyRestoredForFTBError &&
      y.minimum.contact.year.contains r.revivedOn &&
      r.suspendedOrForfeitedUnder23301On.stamp < y.minimum.contact.year.first.stamp

def Returned (revival : Bool) (x : NewContact) :=
  let y := x.annual
  let t := y.minimum.contact
  ¬ Dormant t ∧ y.minimum.classification = .corporation ∧
    match x.event with
    | .trading r => t.year.contains r.resumedOn ∧ Business t ∧ ¬revival ∧
      r.endOfImmediatelyFollowingYear.stamp < r.resumedOn.stamp ∧
      ¬(r.subjectToChapter3SinceCessation ∨ Entering y .chapter3 ∨ r.dissolvedOrWithdrewInCessationYear)
    | .status r => r.suspendedOrForfeitedUnder23301On.stamp < t.year.first.stamp ∧
      t.year.contains r.revivedOn ∧ ¬r.retroactivelyRestoredForFTBError ∧ revival

theorem later_period (revival : Bool) (x : NewContact) : returnsToState revival x ↔ Returned revival x := by
  cases h : x.event <;>
    simp [returnsToState,Returned,h,←once_per_change,←doing_business,←no_business_for_fifteen_days] <;> grind

/-- The collection manual allows revival before the current estimates
    have been paid. The prepayment sentence of §23282(a) has no express
    cutoff. Preserve the conditional amount and the administrative position. -/
inductive RevivalAdvance where
  | none
  | verifyPrecondition (minimumOnLiteral23282aDollars : Nat) (ftbAllowsRevivalBeforeEstimate : Bool)
  deriving Repr, ToJson, DecidableEq

structure ReturnCharge where
  forCurrentIncomeYear : Amounts
  prepaymentInAdditionTo23305 : RevivalAdvance
  payBy23281 : Option Nat
  delinquencyRulesApplyToUnpaidMillionths : Nat
  deriving Repr, ToJson, DecidableEq

def renewedCharge (x : NewContact) (b : Base) : ReturnCharge :=
  let due := computeAmounts x.annual.industry x.annual.minimum true b
  match x.event with
  | .trading r => ⟨due,.none,some (max r.resumedOn.stamp r.returnDue.stamp),
      due.chapterTaxBeforeCreditsMillionthsOfDollar - r.allowableCreditsMillionths - r.paidByDeadlineMillionths⟩
  | .status _ =>
    let advance := if due.annualFloorDollars > 0 then .verifyPrecondition due.annualFloorDollars true else .none
    ⟨due,advance,none,0⟩

def Renewal (x : NewContact) (b : Base) (v : ReturnCharge) :=
  AmountsDue x.annual.industry x.annual.minimum true b v.forCurrentIncomeYear ∧
  match x.event with
  | .trading r =>
    let tax := v.forCurrentIncomeYear.chapterTaxBeforeCreditsMillionthsOfDollar
    let covered := r.allowableCreditsMillionths + r.paidByDeadlineMillionths
    v.prepaymentInAdditionTo23305 = .none ∧
    v.delinquencyRulesApplyToUnpaidMillionths + min tax covered = tax ∧
    ∃ d, v.payBy23281 = some d ∧ r.returnDue.stamp ≤ d ∧ r.resumedOn.stamp ≤ d ∧
      (d = r.resumedOn.stamp ∨ d = r.returnDue.stamp)
  | .status _ =>
    let floor := v.forCurrentIncomeYear.annualFloorDollars
    v.payBy23281 = none ∧ v.delinquencyRulesApplyToUnpaidMillionths = 0 ∧
    ((floor = 0 ∧ v.prepaymentInAdditionTo23305 = .none) ∨
      (floor ≠ 0 ∧ v.prepaymentInAdditionTo23305 = .verifyPrecondition floor true))

theorem deadline_and_remainder (x : NewContact) (b : Base) (v : ReturnCharge) :
    renewedCharge x b = v ↔ Renewal x b v := by
  cases v
  cases h : x.event <;> simp [renewedCharge,Renewal,h,←greater_charge] <;> grind

def onRenewal (revival : Bool) (x : NewContact) :=
  requireFacts (returnRecords x) chapterGaps <|
    if returnsToState revival x then finding netGaps (x.annual.currentNet.map (renewedCharge x)) else .outside

def SubjectOnReturn (revival : Bool) (x : NewContact) (v : Outcome ReturnCharge) :=
  Supported (returnRecords x) chapterGaps
    ((¬Returned revival x ∧ v = .outside) ∨
     (Returned revival x ∧ Finding netGaps (fun c => ∃ b, x.annual.currentNet = some b ∧ Renewal x b c) v)) v

theorem return_tax (r : Bool) (x : NewContact) (y : Outcome ReturnCharge) :
    onRenewal r x = y ↔ SubjectOnReturn r x y := by
  apply supported Iff.rfl
  have h (v : ReturnCharge) : x.annual.currentNet.map (renewedCharge x) = some v ↔
       ∃ b, x.annual.currentNet = some b ∧ Renewal x b v := by
    simp [Option.map_eq_some_iff,deadline_and_remainder]
  rw [←later_period,←found h]
  cases returnsToState r x <;> simp [eq_comm]

def renewalExample (s : Bool) : NewContact :=
  let p := activeCalifornia nonfinancial
  let opened : Date := ⟨2007,1,2⟩
  let m := { p.minimum with
    enrollments := [⟨false,opened,none,some opened,none⟩]
    priorPeriods := [⟨⟨opened,⟨2007,12,31⟩⟩,true⟩]
    contact := {p.minimum.contact with nexus := ⟨false,false,true,true,[]⟩} }
  let year := {p with minimum := m}
  ⟨year,if s then .status ⟨⟨2022,11,14⟩,⟨2025,6,3⟩,false⟩ else
    .trading ⟨⟨2025,6,3⟩,⟨2023,12,31⟩,⟨2024,12,31⟩,false,false,⟨2026,4,15⟩,8200000000,0⟩⟩

def resumptionRule := rule (SubjectOnReturn false) (onRenewal false) (return_tax false) (renewalExample false)
def revivedRule := rule (SubjectOnReturn true) (onRenewal true) (return_tax true) (renewalExample true)

theorem later_revival_records_both_sources :
    let x := renewalExample true
    let amounts := renewedCharge x ⟨0,10000000,[.additionalBusiness]⟩
    amounts.prepaymentInAdditionTo23305 = .verifyPrecondition 800 true ∧
    amounts.forCurrentIncomeYear.chapterTaxBeforeCreditsMillionthsOfDollar = 8840000000 := by decide +kernel

theorem suspension_in_same_period :
    onRenewal true {(renewalExample true) with event := .status ⟨⟨2025,1,7⟩,⟨2025,6,3⟩,false⟩} = .outside := by
  decide +kernel
end TaxLaw.CheckCorporate
