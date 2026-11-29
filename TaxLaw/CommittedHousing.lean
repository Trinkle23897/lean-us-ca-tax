import TaxLaw.HousingLimits
namespace TaxLaw.WelfareLand
open SourceReading Procedure Merchants Lean
def preservation (tribal : Bool) (fiscal : Nat)
 (allOtherQualification reservedForDevelopment : Bool) (oneCountySpecifiedAcres : Nat) (independent : Bool) :=
 allOtherQualification && !reservedForDevelopment &&
 (if tribal then 2026≤fiscal && fiscal≤2031
  else 1983≤fiscal && fiscal≤2032 && (oneCountySpecifiedAcres<30000 || independent))
theorem tribal_next_period (k d i : Bool) (n : Nat) : preservation true 2025 k d n i = false := by
 simp [preservation]
/-- §214.15.1 includes a liability after expiration of the lien date
    window. Compare construction deadline separately with last exempt year. -/
def developBy (landTrust : Bool) (acquired : Date) : Option Date :=
 let start := if landTrust then 2022 else 2023
 let stop := if landTrust then 2032 else 2028
 if acquired.year≥stop then none
 else some ⟨if acquired.year<start then start+5 else acquired.year+6,1,1⟩
theorem january_cliff :
 developBy false ⟨2022,12,31⟩=some ⟨2028,1,1⟩ ∧
 developBy false ⟨2023,1,1⟩=some ⟨2029,1,1⟩ := by decide
def recaptureValue (abandoned completed : Bool) (proposed qualifiesBuilt : Nat) :=
 if abandoned then proposed else if completed then proposed-qualifiesBuilt else 0
theorem no_unrelated_assessment (a c : Bool) (v w : Nat) : recaptureValue a c v w ≤ v := by
 unfold recaptureValue; split <;> grind
def tribalMinimum (eligibleUnits total : Nat) :=
 total>0 && eligibleUnits≤total && 10*eligibleUnits≥3*total
def conservation : Article "CA:214.02" :=
  ⟨onFacts (fun q : Nat × Bool × Bool × Nat × Bool =>
    let (year,ownerAndActualEligibleUse,reserved,acres,independent) := q
    preservation false year ownerAndActualEligibleUse reserved acres independent)⟩
def tribalConservation : Article "CA:214.03" :=
  ⟨onFacts (fun q : Nat × Bool × Bool =>
    let (year,specialTribalOwnerAndUse,reserved) := q
    preservation true year specialTribalOwnerAndUse reserved 0 false)⟩
def atCost : Article "CA:214.15" :=
  ⟨onFacts (fun q : Bool × Bool × Bool × Bool × Bool =>
    let (otherwiseQualifiedNonprofitOwnerOperator,primaryBuildingOrRehabilitation,lowIncomeFamilyAtCost,zeroInterest,nondiscriminatory) := q
    otherwiseQualifiedNonprofitOwnerOperator && primaryBuildingOrRehabilitation &&
      lowIncomeFamilyAtCost && zeroInterest && nondiscriminatory)⟩
def downpayment : Article "CA:214.15.1" :=
  ⟨onFacts (fun q : Nat × Bool × Bool × Nat × Nat × Bool × Date =>
    let (year,otherwiseQualified,recordedRestrictionsOwnerFirstBuyerLowIncomeAffordable,maximumDown,market,swornStatement,acquired) := q
    (2023≤year && year<2028 && otherwiseQualified && recordedRestrictionsOwnerFirstBuyerLowIncomeAffordable &&
     20*maximumDown≤market && swornStatement, developBy false acquired))⟩
def trustLimit : Article "CA:214.18" :=
  ⟨onFacts (developBy true)⟩
def tribalHousing : Article "CA:237" :=
  ⟨onFacts (fun q : Nat × Nat × Bool × Nat × Nat =>
    let (total,availableOrOccupiedQualifying,eligibleOwnerOperatorAndProfitTerms,partValue,benefitCosts) := q
    (if eligibleOwnerOperatorAndProfitTerms && tribalMinimum availableOrOccupiedQualifying total then partValue else 0,
     benefitCosts))⟩
def tribalAffidavit : Article "CA:259.13" :=
  ⟨onFacts (fun q : Bool × Bool × Bool × Bool =>
    let (timelyClaim,documents237,fullAndClaimedPortionAndOtherDescriptions,incomeRentAndCountAffidavit) := q
    timelyClaim && documents237 && fullAndClaimedPortionAndOtherDescriptions && incomeRentAndCountAffidavit)⟩
end TaxLaw.WelfareLand
