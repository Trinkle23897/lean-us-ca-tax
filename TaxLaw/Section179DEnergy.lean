import TaxLaw.BuildingEnergyLimit

namespace TaxLaw.IncomeDeductionsLaw
open Lean

-- 0–28. The maximum and the enhanced base are indexed separately.
def energyLimitRows (x : EnergyProject) : List EstimateLine :=
  let readYear := energyYears x
  let active := buildingDeductionAvailable x
  let old := pwaException x
  let high := pwa x || old
  let regular := readYear && x.retro.isNone
  let c := x.certificate
  [installmentLine (active && regular) (energyExpense x) ++
     missingEstimate (!x.soleOwnerOrDesignerAndPriorDeductionsVerified) "Check the claimant's share and all deductions on this building.",
   installmentLine active (room179D x) ++
     installmentLine (active && formExpense x != energyExpense x) (formExpense x) ++
     missingEstimate (active && formExpense x != energyExpense x)
       "Form 7205 subtracts prior claims from the maximum. Verify the amount and lookback against §179D(b)(1).",
   installmentLine active (perFoot179D x*x.squareFeet),installmentLine active (perFoot179D x),
   numbers active x.squareFeet,installmentLine active (prior179D x),
   installmentLine (active && !high) (perFoot179D x),
   installmentLine (active && high) (perFoot179D x),
   taxLine (readYear && high) "Increased dollar schedule.",
   quarterDate (readYear && old) x.installationBegins,
   taxLine (readYear && pwa x) "Wage and apprenticeship conditions satisfied.",
   taxLine (readYear && x.prevailingWagesAndCorrectionsVerified) "Covered laborers and mechanics at all contractor tiers meet local wage rules.",
   taxLine (readYear && !old) "Use §45(b)(7)(B) correction and penalty rules.",
   taxLine (readYear && x.apprenticeshipSatisfiedOrExcused) "Section 45(b)(8) requirements satisfied.",
   taxLine high "Apply the prescribed recordkeeping and reporting guidance.",
   taxLine regular "Use ordinary commercial-property definitions.",
   taxLine (regular && active) "Qualified efficient property.",
   taxLine (regular && x.depreciableOrDeemedEligibleForDesigner) "Passes the cost-recovery test.",
   taxLine (regular && x.usLocation && c.withinScope901) "Eligible building.",
   taxLine (regular && x.usLocation) "Domestic building.",
   taxLine (regular && c.withinScope901) "Building in scope of ASHRAE 90.1.",
   taxLine (regular && x.work != .other) "Eligible system.",
   taxLine (regular && x.work == .lighting) "Interior lighting.",
   taxLine (regular && x.work == .climateVentilationHotWater) "Heating, cooling, ventilation or hot water.",
   taxLine (regular && x.work == .envelope) "Building envelope.",
   numbers (regular && ordinaryCertificate c) c.costReductionBP,
   numbers (regular && x.placed.year == x.taxYear) 2007,
   taxLine regular "ASHRAE 90.1-2007 floor.",
   taxLine regular "Use the latest approved standard meeting the four-year rule. For service in 2025–26 this is 2007."]

-- 29–44. Reducing property basis and allocating a designer
-- deduction concern different taxpayers.
def energyTestingRows (x : EnergyProject) : List EstimateLine :=
  let ordinary := energyYears x && x.retro.isNone
  let c := x.certificate
  let design := energyBasis x && designer x
  let active := buildingDeductionAvailable x
  [taxLine (ordinary && c.approvedManual) "Calculation method uses the affirmed California manual under the four-year rule.",
   taxLine (ordinary && listedSoftware c) "Computations use qualified software.",
   taxLine (ordinary && listedSoftware c) "Required certification and output forms.",
   taxLine (ordinary && c.softwareDesignerCertified) "Designer certifies compliance.",
   taxLine (ordinary && c.producesFilingForms) "Filing forms supported.",
   taxLine (ordinary && c.suppliesNotice) "Notice shows features and projected energy costs.",
   installmentLine design x.allocatedCents ++
     taxLine design "Primary designer takes the place of the exempt owner up to the allocation.",
   taxLine design "Eligible exempt entity.",
   taxLine (design && x.claimant == .governmentDesigner) "Government, subdivision, agency or instrumentality.",
   taxLine (design && x.claimant == .tribalOrANCorpDesigner) "Tribal government or Alaska Native Corporation.",
   taxLine (design && x.claimant == .exemptOrgDesigner) "Exempt organization.",
   taxLine (ordinary && c.ownerExplainedFeaturesAndAnnualCosts) "Owner receives explanation.",
   taxLine (ordinary && c.prescribedCertification) "Prescribed certification procedure.",
   taxLine (ordinary && c.inspectedAndTested) "Compliance inspection and testing.",
   taxLine (ordinary && c.individualRecognizedByCertifiedOrganization) "Recognized qualified individual.",
   installmentLine (active && !designer x) (energyExpense x) ++
     taxLine active "Reduce the applicable property basis by the deduction allowed."]

-- 45–79. Date equality at one year is insufficient for the final
-- certificate, and five full years of prior service suffice.
def retrofitRows (x : EnergyProject) : List EstimateLine :=
  let a := x.retro.isSome
  let test (p : Retrofit → Bool) := x.retro.any p
  let take := a && buildingDeductionAvailable x
  let basis := test oldBuilding && x.usLocation
  let rate := cents179D x
  let indexed := x.taxYear == 2025 || x.taxYear == 2026
  let verified := test Retrofit.annualSiteIntensityAndStatusCertifiedAsRequired
  let start := x.placed
  [installmentLine take (energyExpense x) ++
     taxLine take "Deduct in the year of final certification.",
   installmentLine take (room179D x),installmentLine take x.propertyCents,
   taxLine (test (fun r => r.writtenByQualifiedArchitectOrEngineer && r.expectedReductionBP ≥ 2500))
     "Written plan expects at least 25% lower intensity.",
   quarterDate (verified && test (baselineWindow start)) ((x.retro.map Retrofit.baselineDay).getD start),
   taxLine verified "Property status certified.",
   quarterDate (verified && test (finalWindow start)) ((x.retro.map Retrofit.finalDay).getD start),
   taxLine take "Retrofit property qualifies.",
   taxLine (a && x.depreciableOrDeemedEligibleForDesigner) "Eligible for cost recovery.",
   taxLine basis "Installed in a qualified building.",
   taxLine (a && x.work != .other) "Listed system.",
   taxLine (a && x.work == .lighting) "Lighting retrofit.",
   taxLine (a && x.work == .climateVentilationHotWater) "Climate or hot water retrofit.",
   taxLine (a && x.work == .envelope) "Envelope retrofit.",
   taxLine (basis && verified && x.work != .other) "Certified building and system.",
   taxLine basis "Qualified U.S. building at least five years old.",
   taxLine (a && x.usLocation) "Domestic building.",
   quarterDate (test oldBuilding) ((x.retro.map Retrofit.originalService).getD start),
   numbers take ((x.retro.map Retrofit.finalBtu).getD 0),
   numbers verified ((x.retro.map Retrofit.weatherAdjustedBaselineBtu).getD 0),
   taxLine verified "Use prescribed weather adjustments.",
   taxLine a "Apply retrofit definitions.",
   taxLine verified "Use annualized measured site energy intensity in Btu.",
   taxLine (test Retrofit.writtenByQualifiedArchitectOrEngineer) "Licensed architect or engineer with required qualifications.",
   taxLine take "Exclude this retrofit property from the ordinary deduction.",
   taxLine a "Do not import ordinary calculation and testing requirements into the retrofit method.",
   installmentLine (take && designer x) x.allocatedCents,
   installmentLine indexed rate.first ++ installmentLine indexed rate.step ++ installmentLine indexed rate.maximum,
   taxLine indexed "Adjust each separate statutory amount.",
   numbers indexed 2021, taxLine indexed "Round each indexed increase to cents.",
   taxLine indexed "Apply implementing regulations.",
   taxLine indexed "Use guidance taking new and renewable technologies into account.",
   missingEstimate (x.retro.isNone && !x.certificate.planFullyImplemented)
     "Determine recapture when the certified plan has not been fully implemented.",
   taxLine (x.constructionBegins.stamp > 20260630) "Construction began after the sunset."]

def energyRows (x : EnergyProject) :=
  energyLimitRows x ++ energyTestingRows x ++ retrofitRows x

end TaxLaw.IncomeDeductionsLaw
