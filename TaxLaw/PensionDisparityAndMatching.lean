import TaxLaw.EmployerDeferralDesigns

namespace TaxLaw.CorporateEarningsLaw
open Lean (FromJson ToJson)
/-- Salary and that year's OASDI base in newest-first order.
    One period's base/excess rates or pre-offset and actual offset amounts. -/
structure IntegratedBenefits where
  payAndBase : List (Nat × Nat) := []
  averagingYears : Nat := 3
  covered : Nat := 0
  level : Nat := 0
  offsetFormula : Bool := false
  singleYear : Bool := false
  serviceYears : Nat := 0
  baseBP : Nat := 0
  excessBP : Nat := 0
  preOffsetBenefit : Nat := 0
  reduction : Nat := 0
  sameFeatures : Bool := false
  usesAverage : Bool := false
  regulatedDBFactorBP : Option Nat := none
  allUniformityAndAdditionalTests : Option Bool := none
  deriving Repr, ToJson, FromJson

def bestAverage401 (q : IntegratedBenefits) :=
  let incomes := q.payAndBase.map Prod.fst
  let n := min incomes.length (max 3 q.averagingYears)
  let years := List.range (incomes.length + 1 - n)
  ((years.map fun i => ((incomes.drop i).take n).sum).foldl max 0,n)

def finalAverage401 (q : IntegratedBenefits) :=
  let recent := q.payAndBase.take 3
  ((recent.map (fun pair => min pair.1 pair.2)).sum,recent.length)

/-- Full plan year, §1.401(l)-2(d), $176,100 taxable wage base. -/
def integrationFactor2025 (level : Nat) :=
  if level > 176100 then 0 else
  if level == 176100 || level ≤ 35220 then 570 else
  if level ≤ 140880 then 430 else 540

def dcDisparityBP (q : IntegratedBenefits) := min q.baseBP (integrationFactor2025 q.level)

def integratedYears (q : IntegratedBenefits) :=
  min q.serviceYears (if q.singleYear then 1 else 35)

def allowedExcessBP (q : IntegratedBenefits) (factor : Nat) :=
  min q.baseBP (factor * integratedYears q)

def offsetDollarCap (q : IntegratedBenefits) (factor : Nat) :=
  let (pay,n) := finalAverage401 q
  let numerator := min (2 * pay * factor * integratedYears q) (q.preOffsetBenefit * 10000 * n)
  (numerator,20000*n)

def permittedDisparity (x : EmployeeFundTrust) (q : IntegratedBenefits) : Option Bool := do
  let tests ← q.allUniformityAndAdditionalTests
  if !tests || q.level > 176100 then return false
  if !x.db then return decide (q.excessBP ≤ q.baseBP + dcDisparityBP q)
  let factor ← q.regulatedDBFactorBP
  guard (factor ≤ 75 && q.serviceYears > 0 && !q.payAndBase.isEmpty && q.averagingYears ≥ 3)
  if q.offsetFormula then
    let cap := offsetDollarCap q factor
    return q.usesAverage && q.reduction * cap.2 ≤ cap.1
  return q.usesAverage && q.sameFeatures && q.excessBP ≤ q.baseBP + allowedExcessBP q factor

def disparityRules401 (x : EmployeeFundTrust) (q : IntegratedBenefits) : List Finding :=
  let result := permittedDisparity x q
  let rule := instructionIf true
  let dc := !x.db
  let db := x.db && !q.offsetFormula
  let offset := x.db && q.offsetFormula
  let avg := bestAverage401 q
  let finalPay := finalAverage401 q
  let factor := min 75 (q.regulatedDBFactorBP.getD 75)
  let allowed := allowedExcessBP q factor
  let cap := offsetDollarCap q factor
  [instructionIf (result == some true) "Permitted disparity bounds met." ++ instructionIf (result == some false) "Disparity outside limits." ++ reviewIf result.isNone "Supply required regulatory factors, service pay and interaction tests.",
   instructionIf dc "Compare contribution percentages.",
   instructionIf x.db "Compare benefits.",
   ratioIf dc (dcDisparityBP q) 10000,
   ratioIf dc q.baseBP 10000,
   ratioIf dc (integrationFactor2025 q.level) 10000,
   ratioIf dc 570 10000,
   rule "Check employer OASI portion at start of year and reduced integration level factors.",
   rule "Measure employer contributions.",
   ratioIf dc q.excessBP 10000,
   ratioIf dc q.baseBP 10000,
   instructionIf x.db "Apply separate excess and offset rules.",
   instructionIf db "Nonoffset formula.",
   ratioIf db allowed 10000,
   instructionIf (db && !q.sameFeatures) "Extend all excess-side factors and features to lower tier.",
   shareIf (db && avg.2 > 0) avg.1 avg.2,
   rule "Compare benefits attributable to employer contributions.",
   instructionIf offset "Offset formula.",
   shareIf (offset && cap.2 > 0) cap.1 cap.2,
   shareIf (offset && avg.2 > 0) avg.1 avg.2,
   rule "Apply benefit ceilings.",
   ratioIf db allowed 10000,
   ratioIf db 75 10000,
   ratioIf db (75 * min 35 q.serviceYears) 10000,
   ratioIf db q.baseBP 10000,
   shareIf (offset && cap.2 > 0) cap.1 cap.2,
   shareIf (offset && finalPay.2 > 0) (finalPay.1 * 75) (10000 * finalPay.2),
   shareIf (offset && finalPay.2 > 0) (finalPay.1 * 75 * min 35 q.serviceYears) (10000 * finalPay.2),
   shareIf offset q.preOffsetBenefit 2,
   ratioIf (x.db && q.regulatedDBFactorBP.isSome) factor 10000,
   instructionIf (db && q.level > q.covered) "Reduce for excess integration level.",
   instructionIf (offset && finalPay.1 > q.covered*finalPay.2) "Reduce for excess final average compensation.",
   rule "Use employer primary insurance replacement ratios.",
   amountIf offset q.reduction,
   rule "Apply statutory terms.",
   amountIf true q.level,
   amountIf true 176100,
   rule "Integration level must be uniform.",
   rule "Regulations may allow multiple defined benefit levels.",
   rule "Use §414(s) compensation.",
   shareIf (avg.2 > 0) avg.1 avg.2,
   rule "Use highest average over applicable consecutive period of three years or more.",
   rule "Use shorter full service period.",
   shareIf (finalPay.2 > 0) finalPay.1 finalPay.2,
   rule "Take current and two preceding years.",
   rule "Use shorter full service period.",
   rule "Cap each year by its contribution and benefit base.",
   amountIf true q.covered ++ instructionIf true "Average bases for 35 years ending with Social Security retirement year.",
   rule "Project current base without future increases.",
   rule "Apply §415(b)(8).",
   rule "Apply regulatory anti-duplication and age factors.",
   rule "Reduce for unreduced early commencement.",
   rule "Prevent multiple use across plans relying on disparity.",
   rule "Disability under Social Security §223(d) excluded from early benefit reduction.",
   rule "Include employer-derived Tier 2 and supplemental railroad benefits under analogous rules."]

def integratedProfitShare (level : Nat) : IntegratedBenefits :=
  { level, baseBP := 500, excessBP := 1000, allUniformityAndAdditionalTests := some true }

theorem integration_level_just_above_four_fifths_changes_limit :
    permittedDisparity {} (integratedProfitShare 140880) = some false ∧
    permittedDisparity {} (integratedProfitShare 140881) = some true ∧
    permittedDisparity {} (integratedProfitShare 176101) = some false := by decide +kernel

def matchingPercentRules (x : EmployerDeferral) (t : TestingPercentage) : List Finding :=
  let rule := instructionIf true
  let low := comparisonBP t
  let excess := excessTestCents t
  let loan := x.education
  let uniform := uniformStudentMatch loan
  let safe := safeMatchACP x
  let simple := simplePass401 x
  let basic := safe && x.design == .basic
  let auto := safe && x.design == .qaca
  let satisfied := passesPercentage t || correctedPercentage true t || (safe && !x.otherEmployeeContributions)
  [instructionIf satisfied "Meets amount nondiscrimination for tested employee and matching contributions." ++ instructionIf (!satisfied) "Required contribution percentage test unresolved or failed.",
   ratioIf true (averageContributorBP t.high) 10000,
   ratioIf true (125*low) 1000000,
   ratioIf true (min (low*2) (low+200)) 10000,
   instructionIf t.currentYear "Elect current year comparison. Change only where authorized.",
   rule "Aggregate plans grouped for coverage and all employer contributions for same HCE.",
   ratioIf true low 10000,
   centsIf true (totalCounted t.high),
   rule "Divide for each employee by §414(s) compensation.",
   rule "May count qualified nonelective and elective contributions by regulatory election.",
   rule "Use statutory matching terms.",
   rule "Include each specified match type.",
   rule "Defined contribution employer match of employee contribution.",
   rule "Employer match of elective deferral.",
   amountIf uniform (studentLoanPaymentLimit loan),
   rule "Apply §402(g)(3).",
   rule "Qualified nonelective contribution excludes match.",
   rule "Worker cannot elect cash.",
   rule "Payment restricted and vested.",
   amountIf true (studentLoanPaymentLimit loan),
   amountIf true (min loan.applicable402g loan.compensation415 - loan.electiveForYear),
   amountIf true (min loan.applicable402g loan.compensation415),
   amountIf true loan.electiveForYear,
   amountIf true loan.certifiedQualifyingPayments,
   rule "Apply pre-1997 Reform HEA §472 attendance cost at §221(d)(2) eligible institution.",
   rule "Include employees eligible for tested contributions.",
   rule "Count employees refusing participation conditioned on payment.",
   rule "On §410(b)(4)(B) election may exclude otherwise ineligible younger or short-service NHCEs.",
   instructionIf (correctedPercentage true t) "Allow corrective payment or forfeiture if forfeitable, including income through year-end, by next close.",
   centsIf excess.isSome (excess.getD 0) ++ reviewIf excess.isNone "Determine maximum using highest percentage first.",
   centsIf true (totalCounted t.high),
   centsIf t.allowedAfterPercentageLeveling.isSome (t.allowedAfterPercentageLeveling.getD 0),
   rule "Allocate HCE excess by contribution dollars.",
   rule "Follow correction sequence.",
   rule "Determine §402(g) excess deferrals first.",
   rule "Determine ADP excess next.",
   rule "Required corrective distributions exempt from §72(t).",
   centsIf (correctedPercentage true t) (min t.employeeCorrectionPrincipal t.paidWithIncome) ++ instructionIf true "Exclude returned employee principal.",
   rule "Use §414(q).",
   rule "Apply required Treasury regulations including prior year test adjustments.",
   instructionIf simple "SIMPLE satisfies match test.",
   instructionIf simple "SIMPLE contribution terms.",
   instructionIf simple "Exclusive plan.",
   instructionIf simple "Full vesting.",
   instructionIf basic "Basic matching safe harbor.",
   instructionIf basic "Match or nonelective terms.",
   instructionIf basic "Separate notice requirement.",
   instructionIf basic "Satisfy match limits.",
   rule "Additional match requirements.",
   ratioIf safe x.maximumMatchedDeferralBP 10000,
   rule "No increase of rate with deferral level.",
   rule "No HCE preference for same deferral.",
   instructionIf auto "Automatic matching safe harbor.",
   instructionIf auto "Require qualified automatic arrangement.",
   instructionIf auto "Require automatic notice separately.",
   instructionIf auto "Apply matching limits.",
   instructionIf uniform "Treat qualifying education-loan match as matching contribution.",
   instructionIf loan.sameRate "Same rate as elective match.",
   instructionIf loan.sameEligibleWorkers "Restricted to workers eligible for elective match.",
   instructionIf loan.sameEligibleWorkers "Available to all workers eligible for elective match.",
   instructionIf loan.sameVesting "Same vesting terms.",
   rule "Availability does not require actual debt.",
   rule "Generally a payment is no employee contribution.",
   amountIf uniform (studentMatchDeferrals loan) ++ instructionIf uniform "Elect deferral treatment only for specified contribution provisions.",
   rule "May test workers receiving loan matches separately under ADP.",
   rule "May rely on annual worker certification.",
   rule "Refer excess to §4979 excise tax.",
   rule "Treasury must coordinate §§401(a)(13)(B),414(p) with income tax rules."]

def educationAndElective (v : Nat) : EducationMatch :=
  ⟨8000,19000,v,23500,true,true,true,true⟩

theorem student_match_is_limited_by_remaining_compensation :
    studentMatchDeferrals (educationAndElective 16000) = 3000 ∧
    studentMatchDeferrals {educationAndElective 16000 with sameVesting := false} = 0 := by decide +kernel
end TaxLaw.CorporateEarningsLaw
