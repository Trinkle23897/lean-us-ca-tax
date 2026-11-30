import TaxLaw.IncomeCreditHousehold

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw TaxCode.Individual
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

def investmentTripwireRows (f : IncomeCreditFiling) : CreditRows :=
  let x := testedFamily f
  let a := familyRecordKnown f
  let i := x.investments
  let h := x.earnedHistory
  let n := FilingCredit.counted (FilingCredit.members x) (·.countsInFederalTable)
  let p := D.eicParams n
  let y := FilingCredit.disqualifying i
  let limit := D.eicInvestmentLimit.toNat
  let rentCost := i.directlyAllocatedExpensesExInterest+i.properlyAllocatedInterest
  let denied := PersonalCredit.disallowed 2025 h
  let income := fun dollars => [money a dollars]
  [[money (a && y > limit) 0,money a limit],
   income y,income i.includibleInterestDividends,income i.exemptInterest,
   income (i.nontradeRentsRoyalties-rentCost),income i.nontradeRentsRoyalties,income rentCost,
   income i.directlyAllocatedExpensesExInterest,income i.properlyAllocatedInterest,
   income i.signedGainNet1222.toNat,
   income i.disjointPassive469.sum.toNat,
   income (i.disjointPassive469.map Int.toNat).sum,
   income (i.disjointPassive469.map (fun v => (-v).toNat)).sum,
   [note a "Net §469 activities apart from earned income and already counted investment income."],
   -- Published, independently indexed amounts.
   [money a p.eia.toNat,money a p.thrSingle.toNat,money a p.thrJoint.toNat,money a limit],
   [money a (if n == 0 then 4220 else if n == 1 then 6330 else 8890)],
   [note a "Apply §1(f)(3) with substituted base periods."],
   [countWhen a 1995],[countWhen a 2008],[countWhen a 2020],
   [note a "Round thresholds to nearest ten dollars after the joint increment.",money a p.thrJoint.toNat],
   [money a limit,note a "Round the investment cutoff down to a multiple of fifty dollars."],
   [money (a && denied) 0],
   [note (a && denied) "Apply denial periods and applicable eligibility proof."],
   [countWhen (a && h.fraud.any (PersonalCredit.stillBarred 10 2025)) 10],
   [countWhen (a && h.recklessNotFraud.any (PersonalCredit.stillBarred 2 2025)) 2],
   [clause (a && h.earlierDeficiencyProceedings) h.requiredEligibilityProofProvided (.dollars 0)]]

def priorAgeRules (f : IncomeCreditFiling) : CreditRows :=
  let x := testedFamily f
  let numbers := (FilingCredit.gateway x).allFilerNumbersReported32
  let expired := fun (msg : String) => [clause True True (CreditEffect.instruction msg)]
  [[note numbers "Qualifying SSNs issued and reported by the return due date."],
   expired "Temporary childless provisions limited to 2021.",
   expired "Substitute the applicable minimum age.",
   expired "Select age by student and qualifying youth status.",
   expired "Ordinary minimum 19.",expired "Specified student minimum 24.",expired "Eligible foster or homeless youth minimum 18.",
   expired "Eligible student for five calendar months.",
   expired "Former foster youth.",expired "Qualifying foster care at age 14 or later.",expired "Disclosure consent.",
   expired "Certified unaccompanied homeless or at-risk self-supporting youth.",
   expired "Remove upper age limit.",expired "15.3% phase-in and phaseout.",
   expired "Temporary childless dollar amounts.",expired "Earned income amount $9,820.",
   expired "Phaseout amount $11,610.",expired "No index adjustment on these temporary amounts."]

theorem too_much_investment_income (f : IncomeCreditFiling) (known : familyRecordKnown f)
    (excessive : FilingCredit.disqualifying (testedFamily f).investments > 11950) :
    postedEic f = some 0 := by
  have disallowed : ¬ FilingCredit.disqualifying (testedFamily f).investments ≤ D.eicInvestmentLimit.toNat := by
    change ¬ FilingCredit.disqualifying (testedFamily f).investments ≤ 11950
    omega
  simp [postedEic,known,FilingCredit.result32,FilingCredit.clearFor32,disallowed]

inductive EarnedRefundIssue where
  | earnedHousehold (facts : IncomeCreditFiling)
  | federalResources (facts : BenefitRefund)
  deriving Repr, ToJson, FromJson

def earnedIncomePlan : EarnedRefundIssue → Plan CreditEffect
  | .earnedHousehold f => ⟨"US:32",incomeCreditMainRows f ++ investmentTripwireRows f ++
        earnedRefundRows f.refundForBenefits ++ priorAgeRules f⟩
  | .federalResources d => ⟨"US:6409",assistanceRows d⟩

abbrev earnedRefundsRule := readPlan earnedIncomePlan
theorem earnedRefunds_cases (k : String) (x : EarnedRefundIssue) (v : Judgments CreditEffect) :
    resolve (earnedRefundsRule k) x = some v ↔ permits (earnedRefundsRule k) x v :=
  prescribed_effect _ _ _
end TaxLaw.BusinessCreditsLaw
