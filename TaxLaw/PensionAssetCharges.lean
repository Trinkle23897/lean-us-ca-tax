import TaxLaw.MarketEntries
import TaxLaw.PensionFundingCharges
import TaxLaw.PensionAssets
import TaxLaw.Redetermination

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (Resolution resolve permits prescribed_effect)

structure ReturnedAssets where
  -- Verified amounts in dollars. Here netReversion is before the listed
  -- statutory exclusions but excludes the direct transfer to a replacement.
  retirement : EmployeePlan.Termination
  reverted : California.Date
  qualifiesNowOrPreviously : Bool := true
  alwaysExemptEmployer : Bool := false
  governmentPlan : Bool := false
  permissibleEmployeeDistribution : Nat := 0
  eligibleMistakeReturn : Nat := 0
  multiLawOrWithdrawalReturn : Nat := 0
  initialFailureOrDeductionReturn : Nat := 0
  transfer420 : Nat := 0
  qualifyingLegacyESOPTransfer : Nat := 0
  daysAmendmentBeforeTermination : Nat := 0
  amendmentEffectiveImmediately : Bool := true
  allocatedThroughSuspense : Bool := false
  yearsToAllocate : Nat := 1
  unallocableAtReplacementTermination : Nat := 0
  increaseToInactive : Nat := 0
  inactivePayStatus : Nat := 0
  inactiveVestedRecentLeavers : Nat := 0
  eligibleBeneficiaries : Nat := 0
  successorPlanIncluded : Bool := false
  multipleReplacementPlans : Bool := false
  deriving Repr, ToJson, FromJson

def excludedAssets (x : ReturnedAssets) :=
  x.permissibleEmployeeDistribution+x.eligibleMistakeReturn+x.multiLawOrWithdrawalReturn+
    x.initialFailureOrDeductionReturn+x.transfer420+x.qualifyingLegacyESOPTransfer
def reversionApplies (x : ReturnedAssets) :=
  x.qualifiesNowOrPreviously && !x.alwaysExemptEmployer && !x.governmentPlan
def amendedRetirement (x : ReturnedAssets) : EmployeePlan.Termination :=
  let p := x.retirement
  let net := (p.netReversion-excludedAssets x)+x.unallocableAtReplacementTermination
  let timely := x.daysAmendmentBeforeTermination < 60 && x.amendmentEffectiveImmediately
  {p with
    netReversion := if reversionApplies x then net else 0
    timelyAmendmentBenefitPV := if timely then p.timelyAmendmentBenefitPV else 0
    replacementOtherwiseQualified := p.replacementOtherwiseQualified &&
      (!x.allocatedThroughSuspense || (x.yearsToAllocate ≤ 7 && x.yearsToAllocate > 0))
    proRataBenefitsOtherwiseQualified := p.proRataBenefitsOtherwiseQualified &&
      x.amendmentEffectiveImmediately && 100*x.increaseToInactive ≤ 8*p.maximumRevertible}
def employerReversionTax (x : ReturnedAssets) := EmployeePlan.terminationTaxCents (amendedRetirement x)

def returnedPlanAssetsRows (x : ReturnedAssets) : TradeRows :=
  let t := amendedRetirement x
  let q := reversionApplies x
  let tax := ratioIf q (employerReversionTax x) 100
  let legacy := q && x.qualifyingLegacyESOPTransfer > 0
  let replacement := q && EmployeePlan.replacement t
  let transfer := valueIf replacement t.directReplacementBeforeReversion
  let suspense := replacement && x.allocatedThroughSuspense
  let proRata := q && t.proRataBenefitsOtherwiseQualified && 5*t.proRataQualifiedBenefitPV ≥ t.maximumRevertible
  let increase := valueIf proRata t.proRataQualifiedBenefitPV
  let checkLegacy (s : String) := checkIf legacy s

  List.flatten
    [[[tax],
      [tax],
      [valueIf q t.netReversion],
      [valueIf q t.netReversion],
      [valueIf x.alwaysExemptEmployer 0],
      [valueIf x.governmentPlan 0],
      [valueIf q t.netReversion],
      [valueIf q t.netReversion],
      [valueIf q (excludedAssets x)],
      [valueIf q x.permissibleEmployeeDistribution],
      [valueIf q (x.eligibleMistakeReturn + x.multiLawOrWithdrawalReturn + x.initialFailureOrDeductionReturn : Nat)],
      [valueIf q x.multiLawOrWithdrawalReturn],
      [valueIf q x.eligibleMistakeReturn],
      [valueIf q x.initialFailureOrDeductionReturn],
      [valueIf q x.transfer420],
      [valueIf legacy x.qualifyingLegacyESOPTransfer],
      [checkLegacy "90 days to purchase or repay unless extended"],
      [checkLegacy "Suspense allocation at least ratable within seven years"],
      [checkLegacy "Suspense allocation at least ratable within seven years"]],
     List.replicate 3 [checkLegacy "415 addition at original value and no added employer contribution pending allocation"],
     [[checkLegacy "First year minimum and dividend requirements"],
      [checkLegacy "At least half participate"]],
     List.replicate 3 [checkLegacy "Transfer or termination April 1985 through December 1988"],
     [[traceIf legacy "Neither deduction nor credit"],
      [checkLegacy "Attributable amounts qualify too"],
      [dateIf (q && x.reverted.valid) (Procedure.monthEndAfter x.reverted 1)],
      [ratioIf (q && !EmployeePlan.lower t) 50 100],
      [ratioIf replacement 20 100],
      [ratioIf proRata 20 100],
      [transfer],
      [ratioIf q t.alsoActiveInReplacement t.employedActive],
      [ratioIf q (t.maximumRevertible - 4*t.timelyAmendmentBenefitPV : Nat) 4],
      [ratioIf q t.maximumRevertible 4]],
     List.replicate 4 [valueIf q t.timelyAmendmentBenefitPV],
     [[transfer]],
     List.replicate 3 [traceIf replacement "No employer income, deduction or reversion on qualified transfer"],
     [[transfer],
      [traceIf (replacement && !suspense) "Allocate transfer year"],
      [countIf suspense x.yearsToAllocate]],
     List.replicate 3 [checkIf replacement "Reallocate 415-limited amounts to others first"],
     [[checkIf suspense "Allocate earnings at least ratably"]],
     List.replicate 3 [valueIf q x.unallocableAtReplacementTermination],
     [[increase],
      [ratioIf q t.maximumRevertible 5],
      [increase]],
     List.replicate 3 [checkIf proRata "Increase proportional to each accrued benefit's value"],
     [[ratioIf q (8*t.maximumRevertible : Nat) 100]],
     List.replicate 3 [checkIf (replacement || proRata) "Nondiscrimination and annual additions under 415"],
     [[checkIf proRata "Include active, in-pay, recent vested leavers and beneficiaries"],
      [checkIf proRata "Include active, in-pay, recent vested leavers and beneficiaries"],
      [countIf proRata t.employedActive],
      [countIf proRata x.inactivePayStatus]],
     List.replicate 3 [countIf proRata x.inactiveVestedRecentLeavers],
     [[countIf proRata x.eligibleBeneficiaries],
      [checkIf q "Use termination-date present values"],
      [checkIf proRata "Redistribute curtailed increases"],
      [transfer],
      [traceIf (replacement && x.multipleReplacementPlans) "Combination authorized"],
      [traceIf (replacement && x.successorPlanIncluded) "Successor included"],
      [checkIf replacement "Single-employer group"],
      [ratioIf (q && t.bankruptcyLiquidation) 20 100]]]


structure PensionEvents where
  annualFunding : List PensionShortage
  returnsOfAssets : List ReturnedAssets
  deriving Repr, ToJson, FromJson

def pensionEventTax (x : PensionEvents) : Option Nat := do
  let funding ← x.annualFunding.mapM chargeFunding
  guard (x.returnsOfAssets.all (fun r => r.reverted.valid2025 &&
    excludedAssets r ≤ r.retirement.netReversion &&
    r.retirement.alsoActiveInReplacement ≤ r.retirement.employedActive))
  return funding.sum + (x.returnsOfAssets.map employerReversionTax).sum

def offsetBenefits (days : Nat) : ReturnedAssets :=
  {retirement := ⟨100000,75000,100,95,20000,5000,0,true,false,false⟩,
   reverted := ⟨2025,1,3⟩, daysAmendmentBeforeTermination := days}
def pensionChargeExample : PensionEvents := ⟨[criticalShortage],[offsetBenefits 59]⟩

theorem benefit_amendment_counts_termination_day :
    employerReversionTax (offsetBenefits 59) = 1500000 ∧
    employerReversionTax (offsetBenefits 60) = 3750000 ∧
    (Procedure.monthEndAfter (offsetBenefits 59).reverted 1).stamp = 20250228 := by decide +kernel

def pensionAssetTaxCalcRule (k : String) (x : PensionEvents) : Option (Resolution Nat) := do
  guard (["US:4971","US:4980"].contains k)
  let r ← pensionEventTax x
  return .onlyWhen true r r

theorem pensionAssetTaxCalc_exact (k : String) (x : PensionEvents) (r : Nat) :
    resolve (pensionAssetTaxCalcRule k) x = some r ↔ permits (pensionAssetTaxCalcRule k) x r :=
  prescribed_effect _ _ _

inductive PensionAssetIssue where
  | shortage (facts : PensionShortage)
  | returnedPlanAssets (facts : ReturnedAssets)
  deriving Repr, ToJson, FromJson

def pensionAssetTaxPlan : PensionAssetIssue → Plan TradeEffect
  | .shortage x => ⟨"US:4971",shortageRows x⟩
  | .returnedPlanAssets x => ⟨"US:4980",returnedPlanAssetsRows x⟩

abbrev pensionAssetTaxRule := readPlan pensionAssetTaxPlan
theorem pensionAssetTax_cases (k : String) (x : PensionAssetIssue) (v : Judgments TradeEffect) :
    resolve (pensionAssetTaxRule k) x = some v ↔ permits (pensionAssetTaxRule k) x v :=
  prescribed_effect _ _ _

end TaxLaw.BusinessCreditsLaw
