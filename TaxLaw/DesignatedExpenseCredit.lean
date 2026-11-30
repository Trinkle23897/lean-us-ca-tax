import TaxLaw.BusinessCreditEffects
import TaxLaw.EmployerServices

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw
open California (Date)

/-- Financial inputs only. Regulatory status and relationship determinations are
    supplied externally. Dates of testing and approval are strictly exclusive. -/
structure DesignatedCost where
  under505iHumanExemption : Bool
  designated526 : Date
  testDate : Date
  approval505OrLicense351 : Option Date
  designatedTaxpayerOrOnBehalf : Bool
  attributableToDesignatedUse : Bool
  personsInUSAtDesignation : Nat
  noReasonableDomesticRecoveryAtDesignation : Bool
  domestic : Bool
  insufficientDomesticPopulation : Bool
  usPersonOrUnrelatedProvider : Bool
  inHouseEligible41b : Nat
  contractEligibleBefore65pct : Nat
  externallyFunded : Nat
  amountAlsoQualified41AfterAdjustments : Nat
  deriving Repr, ToJson, FromJson

def datesForDesignatedCost (x : DesignatedCost) :=
  x.designated526.valid && x.testDate.valid && x.approval505OrLicense351.all (·.valid)
def beforeApproval (x : DesignatedCost) :=
  x.approval505OrLicense351.all (fun d => x.testDate.stamp < d.stamp)
def dateWindow (x : DesignatedCost) :=
  datesForDesignatedCost x && x.designated526.stamp < x.testDate.stamp && beforeApproval x
def designatedExpenses (x : DesignatedCost) := x.inHouseEligible41b+x.contractEligibleBefore65pct
def asTrial (x : DesignatedCost) : EmployerCredit.TrialBenefit :=
  ⟨dateWindow x && x.under505iHumanExemption && x.designatedTaxpayerOrOnBehalf &&
     x.attributableToDesignatedUse,x.personsInUSAtDesignation,
   x.noReasonableDomesticRecoveryAtDesignation,x.domestic,x.insufficientDomesticPopulation,
   x.usPersonOrUnrelatedProvider,designatedExpenses x,x.externallyFunded,false⟩
def rareAtDesignation (x : DesignatedCost) :=
  x.personsInUSAtDesignation < 200000 ||
    (200000 < x.personsInUSAtDesignation && x.noReasonableDomesticRecoveryAtDesignation)
def netTrial (x : DesignatedCost) :=
  if EmployerCredit.eligibleSavings (asTrial x) then designatedExpenses x - x.externallyFunded else 0

theorem external_funding_removed (x : DesignatedCost) :
    netTrial x + min (designatedExpenses x) x.externallyFunded ≤ designatedExpenses x := by
  unfold netTrial
  split <;> omega

structure TrialYear where
  costsPaidOrIncurredThisYear : List DesignatedCost
  aggregationAllocationAndFundingKnown : Bool
  elected45C : Bool
  reducedCredit280C : Bool
  deriving Repr, ToJson, FromJson

def trialBase (y : TrialYear) := (y.costsPaidOrIncurredThisYear.map netTrial).sum
def futureResearch (y : TrialYear) := (y.costsPaidOrIncurredThisYear.map
  (fun x => min (netTrial x) x.amountAlsoQualified41AfterAdjustments)).sum

def designatedRows (y : TrialYear) : CreditRows :=
  let xs := y.costsPaidOrIncurredThisYear
  let known := y.aggregationAllocationAndFundingKnown && xs.all datesForDesignatedCost
  let ok := known && y.elected45C
  let has := fun (f : DesignatedCost → Bool) => ok && xs.any f
  let base := trialBase y
  [[clause known (¬y.elected45C)
      (.fractionalDollars ((if y.reducedCredit280C then 79 else 100)*base) 400),
    clause (!known && y.elected45C) False (.review "Check regulatory dates, expense allocation and external funding.")],
   [note ok "Determine qualified expenses under the modified §41(b) rules."],
   [money ok base],
   [note ok "Apply both statutory substitutions."],
   [note ok "Use clinical testing in the in-house and contract expense tests."],
   [note ok "Use 100% for the §41(b)(3)(A) contract percentage."],
   [money ok (xs.map DesignatedCost.externallyFunded).sum, note ok "Exclude funded amounts."],
   [note (has (fun x => (asTrial x).designationWindowAndAllConditions && rareAtDesignation x))
     "Qualifying human clinical testing."],
   [note (has (·.under505iHumanExemption)) "Exemption met."],
   [note (has dateWindow) "Within the designation and approval window."],
   [note (has (fun x => x.designated526.stamp < x.testDate.stamp)) "After designation."],
   [note (has beforeApproval) "Before approval or licensing."],
   [note (has (·.designatedTaxpayerOrOnBehalf)) "Testing by or for the designation holder."],
   [note (has (·.attributableToDesignatedUse)) "Limited to the designated use."],
   [money ok base,note ok "Remove qualified expenses from the current §41 calculation."],
   [money ok (futureResearch y),note ok "Qualified §41 portion enters later research bases."],
   [note (has rareAtDesignation) "Literal §45C(d)(1) population test."],
   [note (has (·.personsInUSAtDesignation < 200000)) "Below 200,000."],
   [note (has (fun x => 200000 < x.personsInUSAtDesignation && x.noReasonableDomesticRecoveryAtDesignation))
     "Above 200,000 with no reasonable expectation of recovery from domestic sales."],
   [note ok "Evaluate facts at designation."],
   [note (has (fun x => !x.domestic && !(x.insufficientDomesticPopulation && x.usPersonOrUnrelatedProvider)))
     "Foreign costs disallowed."],
   [note (has (fun x => !x.domestic && x.insufficientDomesticPopulation)) "Insufficient domestic testing population."],
   [note (has (fun x => !x.domestic && x.usPersonOrUnrelatedProvider)) "US person or unrelated provider."],
   [note known "Apply §41(f)(1) and (2) aggregation rules."],
   [note y.elected45C "Prescribed annual election required."]]

def exampleTrial : DesignatedCost :=
  ⟨true,⟨2025,1,5⟩,⟨2025,7,14⟩,some ⟨2025,7,15⟩,true,true,110000,false,true,false,false,
    40000,10000,10000,32000⟩

theorem designated_date_boundaries :
    netTrial exampleTrial = 40000 ∧
    netTrial {exampleTrial with testDate := ⟨2025,7,15⟩} = 0 ∧
    netTrial {exampleTrial with testDate := exampleTrial.designated526} = 0 ∧
    netTrial {exampleTrial with domestic := false, insufficientDomesticPopulation := true} = 0 :=
  by decide +kernel

end TaxLaw.BusinessCreditsLaw
