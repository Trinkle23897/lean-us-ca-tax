import TaxLaw.SimplifiedPensionWageTests

namespace TaxLaw.CorporateEarningsLaw
open Lean (FromJson ToJson)
open California RetirementLaw

structure SalaryReductionPlan where
  employer : SimpleEmployer
  atLimit : AtLimit
  yearsOver100WithoutAcquisition : Option Nat := none
  transaction : Option Date := none
  eligibleContinuityAndButForTransaction : Bool := false
  eligibilityByMoreGenerousTerms : Bool := false
  excluded410b3 : Bool := false
  previousCompensation : List Nat
  expected : Nat
  pay : Nat
  deferrals : Nat
  studentCertifiedAndUniform : Nat := 0
  nonelective : Bool := false
  reducedMatchBP : Option Nat := none
  priorReducedYearsOfFour : Nat := 0
  properNotice : Bool := true
  optionalUniformBP : Nat := 0
  daysInSimple : Nat := 365
  takesUpSafeHarborNextDay : Bool := false
  safeHarborAnnualIncludingCatchUp : Nat := 0
  safeHarborDeferrals : Nat := 0
  qualifiedVoluntaryIRA : Bool := false
  deriving Repr, FromJson, ToJson

def simpleTransitionProtection (p : SalaryReductionPlan) :=
  p.eligibleContinuityAndButForTransaction && p.transaction.any
    (fun d => d.valid && d.year ≤ 2025 && d.year+2 ≥ 2025)

def eligibleSimpleSize (p : SalaryReductionPlan) :=
  qualifiedCount p.employer ≤ 100 ||
  p.yearsOver100WithoutAcquisition.any (fun n => n ≥ 1 && n ≤ 2) || simpleTransitionProtection p

def simpleEmployeeRequired (p : SalaryReductionPlan) :=
  !p.excluded410b3 && p.expected ≥ 5000 && (p.previousCompensation.filter (5000 ≤ ·)).length ≥ 2

structure EmployerMatchYear where
  baseLimit : Nat
  deferralLimit : Nat
  studentMatched : Nat
  requiredUnits : Nat
  optionalUnits : Nat
  acceptanceUnits : Nat
  combinedDeferralsTooHigh : Bool
  deriving Repr, ToJson, DecidableEq, Inhabited

/-- Contribution amounts in ten-thousandths of one dollar to retain exact matching percentages. -/
def salaryPlanContributions (p : SalaryReductionPlan) : Option EmployerMatchYear := do
  guard (eligibleSimpleSize p && (simpleEmployeeRequired p || p.eligibilityByMoreGenerousTerms) &&
    p.atLimit.plan == .simpleIRA && p.optionalUniformBP ≤ 1000 && p.daysInSimple > 0 &&
    p.daysInSimple ≤ 365 && (p.daysInSimple == 365 || p.takesUpSafeHarborNextDay))
  let k ← simpleRule p.employer
  let percent := standardPercentages k
  guard (!p.nonelective || (p.properNotice && p.reducedMatchBP.isNone))
  guard (p.reducedMatchBP.all (fun n => p.properNotice && 100 ≤ n && n < percent.1*100 &&
    p.priorReducedYearsOfFour < 2 && k != .electedWithHigherEmployerContribution))
  let base := simpleDollar k
  let upper := base+extra25 {p.atLimit with simple := k}
  let training := if p.nonelective then 0 else min p.studentCertifiedAndUniform (min upper p.pay-p.deferrals)
  let pay := if p.pay ≥ 5000 then min 350000 p.pay else 0
  let limited := min p.deferrals (min upper p.pay)
  let required := if p.nonelective then pay*percent.2*100
    else min ((limited+training)*10000) (p.pay*p.reducedMatchBP.getD (percent.1*100))
  let supplemental := min (5100*10000) (pay*p.optionalUniformBP)
  let weighted := upper*p.daysInSimple+p.safeHarborAnnualIncludingCatchUp*(365-p.daysInSimple)
  let fails := (p.deferrals+p.safeHarborDeferrals)*365 > weighted
  return ⟨base,upper,training,required,supplemental,upper*10000+required+supplemental,fails⟩

def salaryReductionRows (p : SalaryReductionPlan) : List Finding :=
  let rule := instructionIf true
  let result := salaryPlanContributions p
  let s := result.getD default
  let valid := result.isSome
  let k := simpleRule p.employer
  let count := qualifiedCount p.employer
  let transaction := simpleTransitionProtection p
  let replacement := p.daysInSimple < 365 && p.takesUpSafeHarborNextDay
  let elected := k == some .electedWithHigherEmployerContribution
  let enhancedSmall := k == some .automatic
  let normal := k == some .standard
  [instructionIf valid "Treat eligible IRA as SIMPLE.",
   rule "Require immediate vesting, participation and administrative safeguards.",
   rule "Accept stated SIMPLE and permitted rollover contributions only.",
   rule "Use a written arrangement of an eligible employer.",
   rule "Offer participating workers a salary reduction election.",
   rule "Deposit employer deferrals to SIMPLE.",
   rule "Offer cash instead.",
   amountIf valid s.deferralLimit ++ instructionIf valid "Express the deferral election as a percentage.",
   shareIf (valid && !p.nonelective) s.requiredUnits 10000,
   shareIf valid s.optionalUnits 10000,
   rule "Permit only specified employer contributions.",
   amountIf valid (min 350000 p.pay),
   shareIf (valid && p.nonelective) s.requiredUnits 10000 ++ instructionIf p.nonelective "Give timely notice before the sixty-day election window.",
   amountIf p.nonelective (min 350000 p.pay),
   ratioIf elected 3 100,
   rule "Define employer and percentage.",
   countIf true count ++ instructionIf (count ≤ 100) "Count previous-year employees paid at least $5,000.",
   instructionIf (eligibleSimpleSize p && count > 100) "Use two-year growth grace, subject to special rules for acquisitions.",
   ratioIf (!elected) 3 100,
   ratioIf p.reducedMatchBP.isSome (p.reducedMatchBP.getD 0) 10000 ++ instructionIf p.reducedMatchBP.isSome "Uniform reduction requires prior notice and at least 1%. Permit only two reduced years in five.",
   rule "Count pre-adoption years at the usual rate.",
   ratioIf elected 4 100,
   rule "Require exclusive plan since inception including predecessors, except separate union employee arrangements.",
   rule "Use section 219(g)(5)(A) and (B) plans.",
   amountIf valid s.baseLimit,
   amountIf (valid && enhancedSmall) 17600,
   amountIf (valid && elected) 17600,
   amountIf (valid && normal) 16500,
   rule "Set the initial enhanced ceiling at 110 percent of the standard 2024 dollar amount.",
   rule "Index the $10,000 base after 2005 from the July 2004 quarter rounding down in $500 steps.",
   rule "Index the enhanced amount separately after 2024 from the July 2023 quarter.",
   rule "Check employer, predecessors and controlled group for plans covering substantially the same employees within the three years before starting SIMPLE.",
   amountIf valid s.studentMatched,
   amountIf valid (min p.pay s.deferralLimit),
   amountIf valid p.deferrals,
   rule "Define eligible student loan payments for matching only.",
   rule "Require worker certification of repayment of a qualified section 221(d)(1) education loan.",
   rule "Use the expense definition in 401(m)(4)(D).",
   rule "Require the same access to loan matching.",
   rule "Exclude otherwise ineligible workers.",
   rule "Offer loan matching to all otherwise eligible workers.",
   amountIf valid 5100,
   rule "Index the additional contribution ceiling after 2024.",
   rule "Use section 1(f)(3) with 2023 base.",
   rule "Round to the nearest $100.",
   instructionIf (enhancedSmall && count > 25) "Preserve the automatic small-plan classification for two growth years unless due to specified transactions.",
   rule "Require nonforfeitable contribution rights.",
   instructionIf (simpleEmployeeRequired p) "Give each required worker eligibility.",
   countIf true ((p.previousCompensation.filter (5000 ≤ ·)).length),
   amountIf true p.expected,
   rule "Allow salary reduction or provide nonelective amounts.",
   instructionIf p.excluded410b3 "May omit employees excluded by section 410(b)(3).",
   rule "Require the following administration conditions.",
   rule "Make timely employer payments.",
   rule "Deposit deferrals within 30 days after the relevant month ends.",
   rule "Deposit matching or substitute contributions by the 404(m)(2)(B) date.",
   rule "Permit stopping anytime. May delay resumption until the next year.",
   rule "Allow elections and changes during sixty days before each year and initial eligibility.",
   rule "Apply the special definitions.",
   rule "Use section 6051(a)(3) and (8) compensation ignoring 3401(a)(3).",
   rule "Use net self-employment earnings before SIMPLE contributions including 1402(c)(6) service.",
   rule "Include self-employed section 401(c)(1) workers.",
   rule "Use calendar years.",
   rule "Permit a designated institution with written notice of freedom to transfer without cost or penalty.",
   rule "Replace the usual IRA contribution limits.",
   shareIf valid s.acceptanceUnits 10000,
   shareIf valid s.acceptanceUnits 10000,
   rule "Do not treat a self-employed person's match as elective.",
   instructionIf transaction "Protect against specified violations due to an acquisition, disposition or similar transaction.",
   rule "Require continuity under 410(b)(6)(C)(i)(II).",
   rule "Require the plan otherwise to satisfy the tests absent the transaction.",
   rule "Limit transition relief to specified requirements.",
   rule "Protect eligible-employer classification.",
   rule "Protect the sole-plan test.",
   rule "Protect participation.",
   optionalDate (p.transaction.map fun d => (⟨d.year+2,12,31⟩ : Date)),
   instructionIf replacement "May terminate during the year and establish the qualifying safe harbor immediately the next day.",
   instructionIf (replacement && s.combinedDeferralsTooHigh) "Both arrangements violate their deferral limit when combined deferrals exceed the day-weighted sum.",
   shareIf replacement (s.deferralLimit*p.daysInSimple) 365,
   shareIf replacement (p.safeHarborAnnualIncludingCatchUp*(365-p.daysInSimple)) 365,
   rule "Use the remaining portion of the year after termination.",
   rule "Require the safe harbor under section 401(k)(11), (12), (13), or (16).",
   rule "Require employee election for Roth SIMPLE status.",
   rule "Apply deemed IRA conditions.",
   rule "Require voluntary deposits into a separate account or annuity established under the employer plan.",
   rule "Require satisfaction of section 408 or 408A as applicable.",
   instructionIf p.qualifiedVoluntaryIRA "Treat the account as an individual retirement plan apart from the employer plan.",
   rule "Preserve employer plan qualification despite a deemed IRA.",
   rule "Apply the relevant definitions.",
   rule "Include specified qualified plans and eligible governmental section 457 plans.",
   rule "Exclude contributions mandatory under section 411(c)(2)(C).",
   rule "Require an employee election to contribute.",
   rule "Require designation for this treatment.",
   rule "Determine excess contribution tax under section 4973.",
   rule "Determine insufficient distribution tax under section 4974."]

def expandingSalaryArrangement (since25 : Nat) : SalaryReductionPlan :=
  {employer := growingFirm since25, atLimit := {ageCap 62 with plan := .simpleIRA},
   previousCompensation := [5000,5200], expected := 120000, pay := 120000, deferrals := 1000,
   studentCertifiedAndUniform := 5000, optionalUniformBP := 600}

theorem higher_match_begins_after_size_grace :
    (salaryPlanContributions (expandingSalaryArrangement 2)).map (·.requiredUnits) = some 36000000 ∧
    (salaryPlanContributions (expandingSalaryArrangement 3)).map
      (fun s => (s.requiredUnits,s.optionalUnits,s.deferralLimit)) = some (48000000,51000000,22850) :=
  by decide +kernel

def switchesMidyear (deferrals : Nat) :=
  let plan := expandingSalaryArrangement 2
  salaryPlanContributions {plan with
    daysInSimple := 146, takesUpSafeHarborNextDay := true,
    safeHarborAnnualIncludingCatchUp := 34750, safeHarborDeferrals := deferrals}

theorem replacement_plan_shares_day_weighted_cap :
    (switchesMidyear 28990).map (·.combinedDeferralsTooHigh) = some false ∧
    (switchesMidyear 28991).map (·.combinedDeferralsTooHigh) = some true := by decide +kernel
end TaxLaw.CorporateEarningsLaw
