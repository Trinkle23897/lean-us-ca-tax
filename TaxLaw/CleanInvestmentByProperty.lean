import TaxLaw.CleanOutputByUse

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

def investmentRateRows (x : CleanPlant) (applies : Bool) : CreditRows :=
  let p := x.labor
  let high := Production.alternative (plantGenerator x)
  [[note applies "Determine investment percentage before bonuses."],
   [rateWhen (applies && !high) 600],
   [note (applies && high) "Alternative percentage."],
   [countWhen (applies && x.netWatts < 1000000) x.netWatts],
   [note (applies && beforeGuidance p) "Early construction start."],
   [note (applies && constructionPwa p) "Wage and apprenticeship conditions at service."],
   [note (applies && p.construction.all wageMet) "Applicable construction wages. Review later alteration or repair wages separately."],
   [note (applies && apprenticeshipMet p.began p.training) "Apprenticeship requirements."],
   [rateWhen (applies && high) 3000]]

def cleanInvestmentRows (x : CleanPlant) : CreditRows :=
  let p := plantGenerator x
  let k := plantKnown x
  let a := investmentEligible x
  let storage := x.technology == .storage
  let facility := a && !storage
  let stored := a && storage
  let h := Production.alternative p
  let b := x.basis
  let d := x.labor.began
  let energy := a && p.energyRegion
  let content := domesticThreshold .cleanInvestment d (x.technology == .offshoreWind)
  let threshold := fun (test : Bool) => [rateWhen (d.valid && test) content]
  let linked := interconnectCost b.qualifiedCapitalInterconnectionPlacedThisYear x.netWatts
  let has := fun (c : PreviousPlantCredit) => [money (x.allowedBeforeOrCurrently.contains c) 0]
  let raw := investmentBeforeReductions x
  let n := cleanITC x
  let basis := cleanEquipmentBasis x
  let fuelException := x.technology == .fuelCell && d.valid && d.year > 2025
  [[money k n,money a (Incentives.basisPart true n),note a "Determined credit followed by ordinary §50(c) basis reduction.",
    requireReview (!k) "Confirm qualified basis, emissions, date, allocation and any progress expenditures.",
    requireReview (!h && !x.labor.recordsRatesAllContractorsAndReliefConfirmed) "Check higher rate and subsequent repair obligations."],
   [money facility n],
   [money stored n]] ++ investmentRateRows x facility ++ investmentRateRows x stored ++
  [[rateWhen energy (if h then 1000 else 200)],
   [note energy "Add percentage points for energy community."],
   [rateWhen (energy && !h) 200],
   [rateWhen (energy && h) 1000],
   [rateWhen (a && domesticMet x.products content) (if h then 1000 else 200)],
   threshold (d.stamp < 20250616),
   threshold (d.stamp ≥ 20250616 && d.year == 2025),
   threshold (d.year == 2026),
   threshold (d.year > 2026),
   [money facility basis],
   [money (facility && eligibleEquipment b) (b.placedBasis-b.rehabilitation47)],
   [money facility linked],
   [money facility b.qualifiedCapitalInterconnectionPlacedThisYear],
   [note (x.netWatts ≤ 5000000) "At most five megawatts AC for interconnection costs."],
   [clause facility False (.date x.service)],
   [note (facility && linked > 0) "Capitalized interconnection expense."],
   [note (eligibleEquipment b) "Qualified property."],
   [note (b.tangiblePersonal || b.integralOtherTangibleNonBuilding) "Tangible property."],
   [note b.tangiblePersonal "Tangible personal property."],
   [note b.integralOtherTangibleNonBuilding "Integral other tangible property excluding buildings and structural components."],
   [note b.depreciable "Depreciation or substitute amortization allowed."],
   [note b.constructed "Construction completed by taxpayer."],
   [note b.originalUseAcquisition "Original use commences with taxpayer."],
   [note facility "Qualified facility."],
   [note (!storage) "Electric generation."],
   [clause k (x.service.year < 2025) (.date x.service)],
   [note (x.emissions.anticipatedMilligramsPerKwh.any (· ≤ 0)) "Anticipated emissions nonpositive."],
   [note (facility && x.evidence != .original) "Only added capacity or new unit under §45Y(b)(1)(C)."],
   [note (emissionsKnown x.emissions) "Apply §45Y(b)(2) rate methodology."],
   [money (incompatibleCredit x) 0],
   has .renewable,has .advanced,has .sequestration,has .legacyNuclear,has .cleanOutput,has .energy,has .coal,
   [money (incompatibleCredit x) 0,note k "Review §38 allowances in current and all earlier years."],
   [note (linked > 0) "Apply modified §48(a)(8) interconnection definition."],
   [money facility b.rehabilitation47],
   [money (!storage && materialBarred x) 0],
   [note k "Apply §45Y(e) emissions definitions."],
   [money stored b.placedBasis],
   [note (storage && b.storageQualified48c6) "Section 48(c)(6) without its construction sunset."],
   [money (storage && materialBarred x) 0],
   [requireReview (!x.incrementalOrdinaryAmountsAndOwnershipVerified) "Check former §46(c)(4), (d) progress expenditures."],
   [money a (raw-fundedCredit x.funding raw)],
   [note a "Section 48(a)(10) wage obligations and post-service recapture apply.",
    requireReview (cleanRepairReview x) "Check cure or recapture of the original increase for later repairs."],
   [note (apprenticeshipMet d x.labor.training) "Apply §45(b)(8)."],
   [rateWhen (a && x.products.directPay6417) (100*directPayPct x.products p.domesticCertified x.netWatts d)]] ++
  foreignElectricityRows x ++ phaseAndSunsetRows x ++
  [[note storage "Separate storage is exempt from wind or solar termination."],
   [note k "Apply §45Y(e) greenhouse gas definition."],
   [note (recaptureEmissions x.emissions) "Above ten grams CO2e per kWh. Cease to be investment credit property under §50 in determination year."]] ++
   capacityRows x.award x.service (capacityEligible x) (!x.emissions.combustionOrGasification) x.netWatts basis ++
  [[money (leasedBarred x) 0],
   [note fuelException "Special rule for qualified fuel cells beginning construction after 2025."],
   [note fuelException "Waive anticipated emissions test."],
   [rateWhen fuelException 3000,note fuelException "Fixed percentage without further adjustments."],
   [note fuelException "Emissions recapture rule inapplicable."],
   [note k "Treasury rate methodology and emissions recapture guidance."]]

theorem ten_gram_recapture_test :
    let t := (cleanFacility .cleanInvestment 15).emissions
    recaptureEmissions {t with treasuryRecaptureFinding := some 10000} = false ∧
    recaptureEmissions {t with treasuryRecaptureFinding := some 10001} = true := by decide +kernel

inductive CleanPlantClaims where
  | electricityIssued (facts : CleanPlant)
  | electricityBasis (facts : CleanPlant)
  deriving Repr, ToJson, FromJson
def cleanPlantPlan : CleanPlantClaims → Plan CreditEffect
  | .electricityIssued x => ⟨"US:45Y",cleanOutputRows x⟩
  | .electricityBasis x => ⟨"US:48E",cleanInvestmentRows x⟩
abbrev cleanPlantRule := readPlan cleanPlantPlan
theorem cleanPlant_cases (k : String) (x : CleanPlantClaims) (v : Judgments CreditEffect) :
    resolve (cleanPlantRule k) x = some v ↔ permits (cleanPlantRule k) x v :=
  prescribed_effect _ _ _

end TaxLaw.BusinessCreditsLaw
