import TaxLaw.EmployeeProtectionInTrust

namespace TaxLaw.CorporateEarningsLaw
open Lean (FromJson ToJson)
open California

/-- Counts within a uniform workforce stratum after statutory exclusions.
    Changes from protected mergers are removed before comparison.
    The normal costs apply to the same final-year roster under two formulas. -/
structure ClosureOfAccruals where
  workforce : Nat := 0
  minimumDailyBenefiting : Nat := 0
  multiCollectivelyBargained : Bool := false
  acquisitionGrace : Bool := false
  freezeAdopted : Option Date := none
  frozenAll : Bool := false
  passedAtFreeze : Bool := false
  closed : Option Date := none
  yearsIncludingPredecessor : Nat := 0
  startFeatures : Nat := 0
  endFeatures : Nat := 0
  amendmentSubstantiallyRaisedFeatureValue : Bool := false
  startBeneficiaries : Nat := 0
  endBeneficiaries : Nat := 0
  changedFormula : Bool := false
  currentNormal : Nat := 0
  counterfactualNormal : Nat := 0
  featuresThreeYears : Bool := false
  dbThreeYears : Bool := false
  laterDBChangesFair : Bool := false
  makeWholeForLostAccruals : Bool := false
  replacementIncludesMatch : Bool := false
  replacementThreeYears : Bool := false
  laterDCChangesFair : Bool := false
  deriving Repr, ToJson, FromJson

def grewOverHalf (early late : Nat) : Bool := decide (3*early < 2*late)
def largeBenefitIncrease (q : ClosureOfAccruals) :=
  q.changedFormula && grewOverHalf q.counterfactualNormal q.currentNormal

def stableBenefits401 (q : ClosureOfAccruals) :=
  q.yearsIncludingPredecessor ≥ 5 && !grewOverHalf q.startBeneficiaries q.endBeneficiaries &&
    !largeBenefitIncrease q

def minimumBenefitHeadcount (size : Nat) := min 50 (max (min size 2) ((2*size+4)/5))

def meetsFrozenMinimum (q : ClosureOfAccruals) :=
  q.freezeAdopted.any (fun d => d.valid && (d.stamp < 20170405 || stableBenefits401 q)) &&
    q.passedAtFreeze && (q.frozenAll || q.closed.any Date.valid)

def dailyCoverageRules (x : EmployeeFundTrust) (q : ClosureOfAccruals) : List Finding :=
  let rule := instructionIf true
  let applies := x.db && !x.government && !q.multiCollectivelyBargained
  let freeze := applies && meetsFrozenMinimum q
  let lower := min q.workforce 2
  let percent := (2*q.workforce+4)/5
  let target := minimumBenefitHeadcount q.workforce
  [instructionIf x.db "Plan must fix actuarial assumptions without employer discretion.",
   countIf applies target ++ instructionIf (applies && !freeze && !q.acquisitionGrace && q.minimumDailyBenefiting < target) "Fails daily minimum at given workforce size.",
   countIf applies 50,
   countIf applies (max lower percent),
   countIf applies percent,
   countIf applies lower,
   instructionIf applies "May exclude §410(b)(3),(4)(A) employees.",
   instructionIf applies "May exclude separately passing §410(b)(4)(B) group only on specified conditions.",
   instructionIf applies "Same plan.",
   instructionIf applies "Comparable benefits no greater.",
   instructionIf applies "No HCE counted in group beyond one year.",
   instructionIf applies "CBA-only plan may exclude outsiders to covered units.",
   instructionIf q.multiCollectivelyBargained "Except bargained multiemployer employees subject to regulations.",
   instructionIf q.acquisitionGrace "Apply §410(b)(6)(C) acquisition transition.",
   instructionIf applies "Use separate lines under §414(r) with election and consent ignoring (2)(A) and (7).",
   instructionIf x.government "Exempt from employee minimum.",
   instructionIf applies "Regulations may separate structures, trusts or arrangements.",
   instructionIf freeze "Deem employee minimum met.",
   optionalDate q.freezeAdopted,
   instructionIf q.frozenAll "Cease all future accruals.",
   instructionIf q.closed.isSome "Future accruals to closed class.",
   instructionIf q.passedAtFreeze "Satisfy minimum at effective date of amendment.",
   instructionIf freeze "Pre-cutoff amendment or qualifying stability.",
   instructionIf (stableBenefits401 q) "Apply §401(o) five-year benefit test with effective amendment as closing date.",
   instructionIf applies "Closing amendment alone permits acquisition transition.",
   instructionIf applies "Continue on qualifying spinoff.",
   rule "Ignore profits and exemption in profit-sharing classification.",
   rule "Designate money-purchase or profit-sharing status as prescribed."]

def closureProtectionRules (q : ClosureOfAccruals) : List Finding :=
  let active := q.closed.any Date.valid
  let rule := instructionIf active
  let old := q.closed.any (fun t => t.stamp < 20170405)
  let stableDB := stableBenefits401 q
  let featureGrowth := grewOverHalf q.startFeatures q.endFeatures
  let featureEra := active && (old || (q.yearsIncludingPredecessor ≥ 5 &&
    !featureGrowth && !q.amendmentSubstantiallyRaisedFeatureValue))
  let benefitEra := active && (old || stableDB)
  let feature := featureEra && q.featuresThreeYears && q.laterDBChangesFair
  let db := benefitEra && q.dbThreeYears && q.laterDBChangesFair
  let dc := benefitEra && q.makeWholeForLostAccruals && q.replacementThreeYears && q.laterDCChangesFair
  [instructionIf feature "Protect closed-class plan from §401(a)(4) failure solely for class and features.",
   instructionIf q.featuresThreeYears "Nondiscriminatory features in closing and following two years.",
   instructionIf q.laterDBChangesFair "Subsequent amendments avoid significant HCE preference.",
   instructionIf featureEra "Pre-April 5, 2017 or qualifying stable feature test.",
   instructionIf db "Aggregate with defined contribution plans and test on benefits basis for §410(b) and nondiscrimination.",
   instructionIf db "Include match.",
   instructionIf db "Include matching §403(b) contracts.",
   instructionIf db "Include ESOP.",
   instructionIf db "Apply companion aggregation.",
   instructionIf db "Include elective §402(g)(3)(A),(C) portion with match.",
   instructionIf db "Test matching as nonelective.",
   instructionIf db "Eligible defined benefit plan.",
   optionalDate q.closed,
   instructionIf q.dbThreeYears "Satisfies coverage and nondiscrimination for three years from closing.",
   instructionIf q.laterDBChangesFair "Subsequent class or benefit amendments avoid significant HCE preference.",
   instructionIf benefitEra "Date or benefit stability exception.",
   rule "Count predecessor plan.",
   countIf active q.yearsIncludingPredecessor,
   instructionIf stableDB "No substantial increase in benefits or coverage in five years before close.",
   rule "Test changes to rights and features separately.",
   instructionIf featureGrowth "Participant growth exceeds half.",
   instructionIf q.amendmentSubstantiallyRaisedFeatureValue "Amendments substantially increased value for whole class.",
   rule "Test increases in benefits and coverage separately.",
   instructionIf (grewOverHalf q.startBeneficiaries q.endBeneficiaries) "Greater than 50 percent more beneficiaries.",
   instructionIf (largeBenefitIncrease q) "Average-benefit increase exceeds statutory test.",
   rule "Disregard growth attributable to eligible new participants.",
   rule "Include entrants from merger, acquisition or similar event within prior seven years.",
   rule "Include entrants from merger with plan in effect at least five years.",
   rule "For feature test require prospective conformance on plan merger.",
   rule "Compare formulas using same participants.",
   instructionIf (!q.changedFormula) "Unchanged formula means unchanged average benefit.",
   instructionIf q.changedFormula "Compare last year under both formulas.",
   amountIf q.changedFormula q.currentNormal,
   amountIf q.changedFormula q.counterfactualNormal,
   instructionIf (largeBenefitIncrease q) "Over 150 percent. Use §430 target normal cost or §433 for CSEC.",
   rule "Treat §413(c) arrangement as single plan.",
   rule "Apply special three-year testing rules.",
   rule "Closing alone is no significant acquisition coverage change.",
   rule "Different plan years alone permit aggregation.",
   rule "Ignore acquisition, divestiture or similar population effects after closure.",
   rule "Permit other applicable coverage and discrimination tests.",
   rule "Allow different plan years when combining plans on benefits basis.",
   rule "Apply spinoff continuation.",
   rule "Carry remaining part of three years of ordinary testing.",
   rule "Continue subsequent amendment safeguard separately.",
   rule "Transfer treatment on satisfying applicable tests.",
   instructionIf (dc && !q.replacementIncludesMatch) "Test make-whole contribution plan on benefits basis.",
   instructionIf q.makeWholeForLostAccruals "Replace lost accruals for closed class.",
   instructionIf q.replacementThreeYears "Three-year nondiscriminatory classification under §410(b)(2)(A)(i).",
   instructionIf q.laterDCChangesFair "Later amendment lacks significant HCE preference.",
   instructionIf benefitEra "Early closing or stability of associated defined benefit plan.",
   instructionIf (dc && !q.replacementIncludesMatch) "Permit further aggregation on benefits basis.",
   instructionIf (dc && !q.replacementIncludesMatch) "Include match.",
   instructionIf (dc && !q.replacementIncludesMatch) "Include matching §403(b) contracts.",
   instructionIf (dc && !q.replacementIncludesMatch) "Include ESOP.",
   instructionIf (dc && !q.replacementIncludesMatch) "Test with deferral portion and treat match as nonelective.",
   instructionIf (dc && q.replacementIncludesMatch) "Protect composition and benefits, rights or features under §401(a)(4) where replacement includes match.",
   instructionIf dc "Preserve spinoff if subsequent amendment safeguards and remaining three-year tests satisfied.",
   rule "Apply closed-class definitions.",
   rule "Require consistent and reasonable nonelective replacement for each participant with same benefit formula, except match exception.",
   rule "Allow multiple classes. Test each closing date separately.",
   rule "Apply §414(q) HCE definition.",
   instructionIf true "Qualified trust exemption under §501(a)."]

def partialFreeze (cost : Nat) : ClosureOfAccruals :=
  { workforce := 211, minimumDailyBenefiting := 40, freezeAdopted := some ⟨2017,4,5⟩,
    passedAtFreeze := true, closed := some ⟨2017,6,1⟩, yearsIncludingPredecessor := 5,
    startBeneficiaries := 40, endBeneficiaries := 60, changedFormula := true,
    currentNormal := cost, counterfactualNormal := 100000, dbThreeYears := true, laterDBChangesFair := true }

theorem freeze_protects_exactly_fifty_percent_growth :
    minimumBenefitHeadcount 211 = 50 ∧
    meetsFrozenMinimum (partialFreeze 150000) = true ∧
    meetsFrozenMinimum (partialFreeze 150001) = false := by decide +kernel

theorem daily_minimum_covers_fractional_worker (n : Nat) :
    2*n ≤ 5*minimumBenefitHeadcount n ∨ minimumBenefitHeadcount n = 50 := by
  unfold minimumBenefitHeadcount
  omega
end TaxLaw.CorporateEarningsLaw
