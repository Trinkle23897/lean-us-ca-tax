import TaxLaw.StateEstimatePeriods

namespace TaxLaw.IncomeDeductionsLaw
open Lean CodeConstructionLaw Payments
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

/-- Independently established share of one *installment* that satisfies
    the stated cause. Amounts describe protected principal, in cents. -/
structure ProtectedPeriod where
  underpaymentCents : Nat
  causedCents : Nat
  due : Date
  year : Nat
  before18566Deadline : Bool
  deriving Repr, ToJson, FromJson

def attributable (p : ProtectedPeriod) := min p.underpaymentCents p.causedCents

inductive EstimateQuestion where
  | federalPeriods (x : FullTaxYear)
  | californiaPeriods (x : CAEstimateYear)
  | californiaPercentages (year requiredDollars : Nat) (annualizedTaxes : Four)
  | prior1998 (begins : Date) (validPriorReturn : Bool) (priorTax : Nat)
  | millionBarrier (x : CAEstimateYear)
  | otherStateChange (p : ProtectedPeriod) (resident soleCauseChangeDefeats18001 : Bool)
  | ftbError (p : ProtectedPeriod) (subject19136or19142 erroneousLevyProcessingOrCollectionDirectCause : Bool)
  | actOf2005 (p : ProtectedPeriod) (causedByEnactment : Bool)
  | actOf2007 (p : ProtectedPeriod) (causedByEnactmentOrChapter802 : Bool)
  deriving Repr, ToJson, FromJson

def estimatePlan : EstimateQuestion → Plan Effect
  | .federalPeriods x => section6654 x
  | .californiaPeriods x => applies19136 x
  | .californiaPercentages y n ai => dates191361 y n ai
  | .prior1998 d eligible tax =>
    let ok := d.valid && d.year==1998
    ⟨"19136.2",[taxLine ok "Disapply the prior-AGI uplift for this taxable year." ++ baseLine (ok && eligible) tax]⟩
  | .millionBarrier x =>
    let ok := validEstimateFacts x && x.year≥2009 && !groupExempt x
    let high := stateMillions x.separate x.agi
    ⟨"19136.3",[
      taxUnless (ok && x.prior.any fun p => p.filed && p.yearOfTwelveMonths) high
        "The prior-return prong remains available." ++
        taxLine (ok && high) "Use current-year liability only when computing the annual requirement." ++
        installmentLine ok (requiredEstimate x),taxLine (x.year≥2009) "Test AGI on the current return."]⟩
  | .otherStateChange p resident changes =>
    ⟨"19136.5",[installmentLine (p.due.valid && p.due.stamp≥19930101 && resident && changes) (attributable p)]⟩
  | .ftbError p subject cause =>
    ⟨"19136.7",[installmentLine (subject && cause) (attributable p),
      taxLine true "FTB shall implement direct-cause protection reasonably."]⟩
  | .actOf2005 p cause =>
    let eligible := p.year == 2005 && cause
    ⟨"19136.12",[installmentLine (eligible && p.before18566Deadline) (attributable p),
      taxLine eligible "Apply the §18601 filing protection to the attributable share for 2005." ++
        installmentLine eligible (attributable p),taxLine true "FTB shall implement both protections reasonably."]⟩
  | .actOf2007 p cause =>
    ⟨"19136.13",[installmentLine (p.year==2007 && p.before18566Deadline && cause) (attributable p)]⟩

def installmentPenaltyRule := readPlan estimatePlan
theorem installmentPenalty_cases (k : String) (q : EstimateQuestion) (v : Judgments Effect) :
    resolve (installmentPenaltyRule k) q = some v ↔ permits (installmentPenaltyRule k) q v :=
  prescribed_effect _ _ _

def causedUsing (year : Nat) : ProtectedPeriod := ⟨125000,80000,⟨year,9,15⟩,year,true⟩
theorem erroneous_collection_limit :
    (decidePlan (estimatePlan (.ftbError (causedUsing 2025) true true))).head? =
      some [.enacted (.cents 80000)] := by decide +kernel
end TaxLaw.IncomeDeductionsLaw
