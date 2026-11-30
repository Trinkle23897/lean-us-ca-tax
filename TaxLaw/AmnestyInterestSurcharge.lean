import TaxLaw.RemissionPerformance
import TaxLaw.SatisfactionByIncomeCredit
import TaxLaw.RelatedIncomeCorrections
import TaxLaw.MonthlyExciseBalances
import TaxLaw.RemissionSurcharge
namespace TaxLaw.StateProcedureLaw
open Lean CodeConstructionLaw
open California (Date)

-- Split tax into disjoint portions. A final deficiency excludes any amount
-- already counted as due on the closing day. Split again for partial credits.
inductive ExtinguishingCredit where
  | none
  | spouseOrCrossYear (credit : DeficiencyCredit)
  | correctedRelatedItem (credit : ChangedIncomeItem)
  deriving Repr, ToJson, FromJson
def crossInterestStops (p : ExtinguishingCredit) (year amount : Nat) : Option (List PendingPeriod) := do
  match p with
  | .none => return []
  | .spouseOrCrossYear q =>
    let spouses := q.accounts == .taxpayerAndSpouse
    guard (q.deficiencyYear == year && amount ≤ interestFreeSatisfaction spouses q)
    let stop ← extinguishedStop spouses q
    return [stop]
  | .correctedRelatedItem q =>
    guard (q.deficiencyYear == year && relatedCorrectionOpen q &&
      (forward19110 q.relationship || reverse19110 q.relationship) && amount ≤ creditForItem q &&
      q.overpaymentMadeFor19110.valid && q.overpaymentMadeFor19110.stamp ≤ q.offsetDay.stamp)
    return [⟨California.Statute.plusDays 1 q.overpaymentMadeFor19110,none⟩]

inductive SurchargeDebt where
  | income (q : TaxPortion) (extinguished : ExtinguishingCredit)
  | sales (q : AssessedBalance)
  deriving Repr, ToJson, FromJson
structure RemissionSurchargeLot where
  election : RemissionApplication
  debt : SurchargeDebt
  payableOnLastDay : Bool
  subsequentFinalOrSelfAssessmentDue : Option Date
  chargedOn : Date
  otherDisqualifierForAmnesty : Bool
  thisAmountInProgramPaymentOrAgreement : Bool
  agreement6832or19008AtStart : Bool
  thisAmountInPreviousAgreement : Bool
  penaltyPaid : Bool
  assertsImproperComputation : Bool
  deriving Repr, ToJson, FromJson
def laterSurchargeLot (p : RemissionSurchargeLot) :=
  !p.payableOnLastDay && p.subsequentFinalOrSelfAssessmentDue.any (fun d =>
    d.valid && (remissionInterval p.election).2.stamp < d.stamp && d.stamp ≤ p.chargedOn.stamp)
def couldRequestRelief (income : Bool) (p : RemissionSurchargeLot) :=
  remissionEligibleYear income p.election && !p.otherDisqualifierForAmnesty &&
    !criminalSnapshotBar income p.election &&
    !(income && amnestyUnderlyingOmission p.election && p.election.omittedShelterReportableUnderVCIorIRS2003_11)
def excludedAmnestyPayment (income : Bool) (p : RemissionSurchargeLot) :=
  let q := p.election
  p.thisAmountInProgramPaymentOrAgreement && validRemissionRequest q &&
    (paidAmnesty income q || (approvedAmnestyPlan q && (!income || q.agreement.any (fun a => planPaidWithin a endOfAmnestyPlan))))
def previousPlanException (income : Bool) (p : RemissionSurchargeLot) :=
  p.agreement6832or19008AtStart && !remissionEnrollment income p.election &&
    (!income || p.thisAmountInPreviousAgreement)
def surchargeInterest (income : Bool) (p : RemissionSurchargeLot) : Option Nat := do
  let endDay := (remissionInterval p.election).2
  match p.debt with
  | .sales b =>
    guard (!income && b.paymentDue.valid && b.paymentDue.stamp ≤ endDay.stamp)
    assessedInterest "6591" {b with paid := endDay}
  | .income q credit =>
    guard (income && q.part == p.election.part && q.kind == .incomeTax &&
      (lastPaymentDay q).stamp ≤ endDay.stamp)
    let stops ← crossInterestStops credit p.election.requestedPeriod.begins.year q.principalCents
    -- For the hypothetical final amount also include section 19113 stops
    -- from the refund counterfactual in otherStopsOnThisPortion.
    let assessed := {q with
      paid := none, asOf := endDay, otherStopsOnThisPortion := stops ++ q.otherStopsOnThisPortion}
    guard (!unresolvedGrace assessed)
    dueInterestCents assessed
def chargedSurcharge (income : Bool) (p : RemissionSurchargeLot) :=
  couldRequestRelief income p && p.chargedOn.valid && (remissionInterval p.election).2.stamp < p.chargedOn.stamp &&
    (p.payableOnLastDay || laterSurchargeLot p) &&
    !excludedAmnestyPayment income p && !previousPlanException income p
def remissionCharge (income : Bool) (p : RemissionSurchargeLot) : Option Nat :=
  if chargedSurcharge income p then (surchargeInterest income p).map (fun n => Merchants.nearest n 50) else some 0
def amnestyChargeRows (src : String) (p : RemissionSurchargeLot) : Plan Effect :=
  let income := src == "19777.5"
  let active := chargedSurcharge income p
  let sum := remissionCharge income p
  let existing := previousPlanException income p
  let excluded := excludedAmnestyPayment income p
  let row := directRow
  let amount := fun (on : Bool) (why : String) =>
    row on why ++ [clause (on && sum.isSome) False (Effect.cents (sum.getD 0)),
      clause (on && sum.isNone) False (.review "Check the due date, covered portion, credits, calendar and statutory rates.")]
  let head := [
    row active "Surcharge on this portion of an amnesty-eligible period." ++
      row existing "Existing agreement protection for a nonparticipant." ++
      row (!income && excluded) "Covered 7073 payment or installment agreement." ++
      [clause (!income && existing && !p.thisAmountInPreviousAgreement) False
        (.review "Check agency application of section 7075 to liabilities outside the existing plan.")],
    amount (active && p.payableOnLastDay) "Half of accrued interest from the statutory tax due date through the last program day.",
    amount (active && laterSurchargeLot p) "Half of interest computed through that day on the distinct final liability."]
  let additional := row active "Additional to other penalties."
  let tail := if income then [
    row (active && laterSurchargeLot p) "Ignore extensions. Apply sections 19107, 19108, 19110 and 19113 to the section 19101 amount.",
    additional,row excluded "Section 19733(a)(4) or (b)(1) amount treated as paid.",
    row active "Article 3 deficiency procedure inapplicable to assessment or collection.",
    row p.penaltyPaid "No credit claim or ordinary refund claim for this penalty.",
    row (p.penaltyPaid && p.assertsImproperComputation) "May claim a refund on the ground of FTB calculation error.",
    row (active && laterSurchargeLot p && p.chargedOn.stamp > 20050331) "Amendments apply to this later amount."]
    else [additional,row active "Article 2 of Chapter 5 deficiency procedure inapplicable to assessment or collection."]
  ⟨src,head ++ tail⟩
def priorProgramBalance (income : Bool) : RemissionSurchargeLot :=
  let due : Date := ⟨2003,4,15⟩
  let tax := {shortIncomeArrear with
    chapter4DateBeforeAccelerationOrExtension := some due, liabilityArose := due, filingDueWithExtensions := due,
    asOf := ⟨2005,3,31⟩, paid := none, paymentExtensionOr19008Agreement := false}
  let sales := {exampleBalance with
    periodEnding := ⟨2002,3,31⟩, reportDue := ⟨2002,4,30⟩, paymentDue := ⟨2002,4,30⟩, paid := ⟨2005,3,31⟩}
  let election := {amnestyIn2005 income with correctTax := 330000 + (if income then 36500 else 120000)}
  ⟨election,if income then .income tax .none else .sales sales,
    false,some ⟨2005,12,16⟩,⟨2006,1,12⟩,false,false,false,false,true,true⟩
theorem surcharge_is_limited_to_amount_paid :
    let p := priorProgramBalance true
    chargedSurcharge true p ∧
    remissionCharge true {p with thisAmountInProgramPaymentOrAgreement := true} = some 0 ∧
    !laterSurchargeLot {p with payableOnLastDay := true} ∧
    (crossInterestStops (.correctedRelatedItem parentCorrection) 2025 401).isNone := by decide +kernel
set_option maxRecDepth 20000 in
theorem two_interest_methods_for_surcharge :
    remissionCharge true (priorProgramBalance true) = some 1769 ∧
    remissionCharge false (priorProgramBalance false) = some 14350 := by decide +kernel
end TaxLaw.StateProcedureLaw
