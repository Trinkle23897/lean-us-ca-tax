import TaxLaw.MarketEntries
import TaxLaw.EnrollmentRules

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (Resolution resolve permits prescribed_effect)
deriving instance Repr, ToJson, FromJson for HealthPlans.Parity
inductive MHGuidance where
  | disclosures | documents | process | comparison | management | formulary | stepTherapy | network | payments | evidence | factors | experimental | classes | emerging | indirect | other
  deriving Repr, DecidableEq, ToJson, FromJson

inductive HealthLimit where
  | unlimited
  | shared
  | separate (mental : Nat) (uniformMedical : Option Nat)
  | categories (mental : Nat) (weightedAmounts : List (Nat × Nat))
  deriving Repr, DecidableEq, ToJson, FromJson

-- Category caps, weights and any treatment of uncapped categories here
-- have already been determined under the applicable regulations.
def meetsParity : HealthLimit → Bool
  | .unlimited | .shared => true
  | .separate _ none => false
  | .separate n (some m) => n ≥ m
  | .categories n w =>
    let denominator := (w.map (·.1)).sum
    denominator > 0 && n*denominator ≥ (w.map (fun pair => pair.1*pair.2)).sum

structure ParityCase where
  criteria : HealthPlans.Parity
  enrollment : HealthPlans.Scope
  lifetime : HealthLimit
  yearly : HealthLimit
  priorGroupedEmployees : Nat
  allowStateSingle : Bool := false
  options : Nat := 1
  substanceBenefits : Bool := false
  medicalOutside : Bool := false
  equivalentOutside : Bool := false
  reasonsAndCriteriaAvailable : Bool := true
  hasNQTL : Bool := false
  termsAndBenefits : Bool := false
  factors : Bool := false
  evidence : Bool := false
  comparativeRecord : Bool := false
  disclosedFindings : Bool := false
  compliantComparison : Bool := false
  reviewRequested : Bool := false
  guidance : MHGuidance := .other
  preliminary : Option California.Date := none
  finalAdverse : Option California.Date := none
  electNextExemption : Bool := false
  notifiedAll : Option California.Date := none
  reportingYear : Nat := 2025
  deriving Repr, ToJson, FromJson

structure ParityResult where
  statutorySmall : Bool
  subject : Bool
  limitationParity : Bool
  disclosuresComplete : Bool
  outOfNetworkParity : Bool
  comparativeAnalysisRequired : Bool
  analysisComplete : Bool
  apparentFailure : Bool
  correctionDue : Option California.Date
  notifyBy : Option California.Date
  nextYearCostCondition : Bool
  exemptionNoticeRequired : Bool
  retainThrough : Option California.Date
  deriving Repr, DecidableEq, ToJson

def parityDetails (x : ParityCase) : ParityResult :=
  let q := x.criteria
  let small := x.priorGroupedEmployees ≥ (if x.allowStateSingle then 1 else 2) && x.priorGroupedEmployees ≤ 50
  let subject := HealthPlans.applies 9812 x.enrollment && q.providesBoth &&
    !q.statutorySmallOrYearExemptionOperativeAfterOtherLaws
  let limits := meetsParity x.lifetime && meetsParity x.yearly &&
    q.withinPredominantFinancialAndTreatmentLimits && !q.separateMentalCostOrTreatmentLimits
  let network := !x.medicalOutside || x.equivalentOutside
  let comparison := subject && x.hasNQTL
  let document := x.termsAndBenefits && x.factors && x.evidence && x.comparativeRecord && x.disclosedFindings
  let failure := subject && (!limits || !network || !x.reasonsAndCriteriaAvailable ||
    (comparison && (!document || !x.compliantComparison)))
  let next := subject && q.actualPlanCost > 0 && HealthPlans.nextYearExemptionTest q
  let notification := next && x.electNextExemption
  ⟨small,subject,limits,x.reasonsAndCriteriaAvailable,network,comparison,document,failure,
    if comparison then x.preliminary.map (California.Statute.plusDays 45) else none,
    if comparison then x.finalAdverse.map (California.Statute.plusDays 7) else none,
    next,notification,if notification then x.notifiedAll.map (fun d => Procedure.months d 72) else none⟩

def parityOutcome (x : ParityCase) : Option ParityResult := do
  guard (x.options > 0 && x.criteria.attributableCostIncrease ≤ x.criteria.actualPlanCost)
  let v := parityDetails x
  if let some d := x.finalAdverse then
    guard (v.correctionDue.any fun t => t.stamp < d.stamp)
  return v

def parityStart : ParityCase :=
  {criteria := ⟨true,false,true,false,true,true,2000,100000⟩,enrollment := HealthPlans.ordinary 64,
    lifetime := .unlimited,yearly := .unlimited,priorGroupedEmployees := 80,hasNQTL := true,
    preliminary := some ⟨2025,1,1⟩,finalAdverse := some ⟨2025,2,16⟩}

theorem financial_limit_and_first_year :
    !meetsParity (.categories 110 [(8,100),(2,151)]) ∧
    meetsParity (.categories 110 [(8,100),(2,150)]) ∧
    !(parityDetails parityStart).nextYearCostCondition ∧
    (parityDetails {parityStart with criteria := {parityStart.criteria with attributableCostIncrease := 2001}}).nextYearCostCondition :=
  by decide +kernel

def comparisonClass : HealthLimit → Nat
  | .unlimited | .separate _ none => 0
  | .shared => 1
  | .separate _ (some _) => 2
  | .categories .. => 3

def mentalParityLawRows (x : ParityCase) : TradeRows :=
  let v := parityDetails x
  let ok (b : Bool) := traceIf b "Applicable"
  let day (t : Option California.Date) := dateIf t.isSome (t.getD ⟨2025,1,1⟩)
  let q := x.criteria
  let a := v.subject
  let n := v.comparativeAnalysisRequired
  let r := n && x.reviewRequested

  List.flatten
    [[[ok (a && meetsParity x.lifetime)],
      [ok (a && comparisonClass x.lifetime == 0)],
      [ok (a && [1,2].contains (comparisonClass x.lifetime))],
      [ok (a && x.lifetime == .shared)],
      [ok (a && comparisonClass x.lifetime == 2 && meetsParity x.lifetime)],
      [ok (a && comparisonClass x.lifetime == 3 && meetsParity x.lifetime)],
      [ok (a && meetsParity x.yearly)],
      [ok (a && comparisonClass x.yearly == 0)],
      [ok (a && [1,2].contains (comparisonClass x.yearly))],
      [ok (a && x.yearly == .shared)],
      [ok (a && comparisonClass x.yearly == 2 && meetsParity x.yearly)],
      [ok (a && comparisonClass x.yearly == 3 && meetsParity x.yearly)]],
     List.replicate 7 [ok (a && q.withinPredominantFinancialAndTreatmentLimits && !q.separateMentalCostOrTreatmentLimits)],
     [[ok (a && v.disclosuresComplete)],
      [ok (a && x.medicalOutside && v.outOfNetworkParity)]],
     List.replicate 5 [checkIf a "Joint compliance guidance and de-identified examples"],
     List.replicate 4 [checkIf a "Information agreements, findings and recommendations"],
     [[countIf a 2],
      [traceIf n "Guidance on comparative standards"],
      [ok (n && x.guidance == .disclosures)],
      [traceIf n "Guidance on comparative standards"],
      [ok (n && x.guidance == .documents)],
      [ok (n && x.guidance == .process)],
      [ok (n && x.guidance == .comparison)],
      [traceIf n "Guidance on comparative standards"],
      [traceIf n "Guidance on comparative standards"],
      [ok (n && x.guidance == .management)],
      [ok (n && x.guidance == .formulary)],
      [ok (n && x.guidance == .stepTherapy)],
      [traceIf n "Guidance on comparative standards"],
      [ok (n && x.guidance == .network)],
      [ok (n && x.guidance == .payments)],
      [ok (n && x.guidance == .evidence)],
      [ok (n && x.guidance == .factors)],
      [ok (n && x.guidance == .experimental)],
      [ok (n && x.guidance == .classes)],
      [ok (n && x.guidance == .emerging)],
      [ok (n && x.guidance == .indirect)],
      [ok (n && x.guidance == .other)],
      [countIf a 60],
      [ok n],
      [ok (n && x.termsAndBenefits)],
      [ok (n && x.factors)],
      [ok (n && x.evidence)],
      [ok (n && x.comparativeRecord)],
      [ok (n && x.disclosedFindings)],
      [countIf true 20],
      [ok (r && !v.analysisComplete)],
      [day v.correctionDue],
      [day v.correctionDue],
      [day v.notifyBy],
      [checkIf r "Confidentiality"],
      [dateIf true ⟨x.reportingYear,10,1⟩],
      [ok r],
      [ok r],
      [ok (r && v.analysisComplete)],
      [ok (r && !v.analysisComplete)],
      [ok (r && v.apparentFailure)],
      [ok (r && v.apparentFailure)],
      [countIf true 18],
      [checkIf r "State information sharing"]],
     List.replicate 3 [traceIf a "Parity of offered benefits"],
     [[ok v.statutorySmall],
      [ok v.statutorySmall],
      [ok v.nextYearCostCondition],
      [countIf a (if q.firstAppliedYear then 2 else 1)],
      [countIf (a && q.firstAppliedYear) 2],
      [countIf (a && !q.firstAppliedYear) 1],
      [day v.retainThrough],
      [ok q.actuarialCertifiedAfterComplyingSixMonths],
      [ok v.exemptionNoticeRequired],
      [ok v.exemptionNoticeRequired]],
     List.replicate 3 [day x.notifiedAll],
     List.replicate 3 [traceIf v.exemptionNoticeRequired "Confidential submissions and public aggregates"],
     [[day v.retainThrough],
      [countIf (x.options ≥ 2) x.options],
      [ok q.providesBoth],
      [ok (x.lifetime != .unlimited)],
      [ok (x.yearly != .unlimited)],
      [ok q.providesBoth],
      [ok (q.providesBoth && !x.substanceBenefits)],
      [ok (q.providesBoth && x.substanceBenefits)]]]

def mentalParityCalcRule (k : String) (x : ParityCase) : Option (Resolution ParityResult) := do
  guard (["US:9812"].contains k)
  let r ← parityOutcome x
  return .onlyWhen true r r

theorem mentalParityCalc_exact (k : String) (x : ParityCase) (r : ParityResult) :
    resolve (mentalParityCalcRule k) x = some r ↔ permits (mentalParityCalcRule k) x r :=
  prescribed_effect _ _ _

inductive MentalParityQuestion where
  | mentalParityLaw (facts : ParityCase)
  deriving Repr, ToJson, FromJson

def mentalParityPlan : MentalParityQuestion → Plan TradeEffect
  | .mentalParityLaw x => ⟨"US:9812",mentalParityLawRows x⟩

abbrev mentalParityRule := readPlan mentalParityPlan
theorem mentalParity_cases (k : String) (x : MentalParityQuestion) (v : Judgments TradeEffect) :
    resolve (mentalParityRule k) x = some v ↔ permits (mentalParityRule k) x v :=
  prescribed_effect _ _ _

end TaxLaw.BusinessCreditsLaw
