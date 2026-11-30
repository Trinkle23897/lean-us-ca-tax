import TaxLaw.CapacityAllocationCredit

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw
open California (Date)

inductive CapacityEvidence where
  | original | newUnit | ferc | independent | transmissionOperator | treasury | unsupported
  deriving DecidableEq, Repr, ToJson, FromJson
inductive PreviousPlantCredit where
  | renewable | advanced | sequestration | legacyNuclear | cleanOutput
  | energy | coal | cleanInvestment
  deriving DecidableEq, Repr, ToJson, FromJson

structure EmissionTest where
  anticipatedMilligramsPerKwh : Option Int
  actualMilligramsPerKwh : Option Int
  treasuryRecaptureFinding : Option Int
  combustionOrGasification : Bool
  lifecycleModelApproved : Bool
  provisional : Bool
  otherwiseReleased : Bool
  measuredAndVerified : Bool
  capturedAndDisposedDomestically : Bool
  secureDisposal : Bool
  qualifiedUtilization : Bool
  ratesReflectPermittedAdjustmentsOnly : Bool
  deriving Repr, ToJson, FromJson

def carbonExcludable (t : EmissionTest) :=
  t.otherwiseReleased && t.measuredAndVerified && t.capturedAndDisposedDomestically &&
    (t.secureDisposal || t.qualifiedUtilization)
def emissionsKnown (t : EmissionTest) :=
  (!t.combustionOrGasification || t.lifecycleModelApproved) && t.ratesReflectPermittedAdjustmentsOnly
def recaptureEmissions (t : EmissionTest) := t.treasuryRecaptureFinding.any (fun v => v > 10000)

structure EquipmentBasis where
  placedBasis : Nat
  rehabilitation47 : Nat
  tangiblePersonal : Bool
  integralOtherTangibleNonBuilding : Bool
  depreciable : Bool
  constructed : Bool
  originalUseAcquisition : Bool
  qualifiedCapitalInterconnectionPlacedThisYear : Nat
  storageQualified48c6 : Bool
  deriving Repr, ToJson, FromJson

def eligibleEquipment (b : EquipmentBasis) :=
  (b.tangiblePersonal || b.integralOtherTangibleNonBuilding) &&
    b.depreciable && (b.constructed || b.originalUseAcquisition)
def interconnectCost (c : Nat) (watts : Nat) := if watts ≤ 5000000 then c else 0

/-- Electricity and basis inputs are net, attributable, incremental 2025
    amounts. A pre-2025 facility may supply only the added unit/capacity.
    Treat separately eligible storage as a distinct property. -/
structure CleanPlant where
  election : Production.Elect
  yearBegins : Date
  technology : CleanTechnology
  labor : LaborCompliance
  service : Date
  us : Bool
  possession : Bool
  netWatts : Nat
  emissions : EmissionTest
  evidence : CapacityEvidence
  allowedBeforeOrCurrently : List PreviousPlantCredit
  materialAssistance : Bool
  specifiedForeign : Bool
  foreignInfluencedExcludingEffectiveControl : Bool
  effectiveControlLinkedToThisFacility : Bool
  leasedResidentialSolarOrWind : Bool
  soldUnrelatedKwh : Nat
  independentMeter : Bool
  otherMeteredKwh : Nat
  chpQualified : Bool
  usefulThermalBtu : Nat
  heatRateBtuPerKwh : Nat
  basis : EquipmentBasis
  products : DomesticProducts
  area : EnergyLocation
  funding : TaxExemptFunding
  patrons : AgriculturalCooperative
  award : CapacityAward
  incrementalOrdinaryAmountsAndOwnershipVerified : Bool
  deriving Repr, ToJson, FromJson

def pfeBarred (x : CleanPlant) := x.yearBegins.stamp > 20250704 &&
  (x.specifiedForeign || x.foreignInfluencedExcludingEffectiveControl || x.effectiveControlLinkedToThisFacility)
def materialBarred (x : CleanPlant) := x.labor.began.year > 2025 && x.materialAssistance
def leasedBarred (x : CleanPlant) := x.yearBegins.stamp > 20250704 && x.leasedResidentialSolarOrWind
def incompatibleCredit (x : CleanPlant) :=
  x.allowedBeforeOrCurrently.any (fun c =>
    !(x.election == .cleanOutput && c == .cleanOutput) &&
    !(x.election == .cleanInvestment && c == .cleanInvestment))
def cleanEquipmentBasis (x : CleanPlant) :=
  let b := x.basis
  if x.technology == .storage then
    if b.storageQualified48c6 then b.placedBasis else 0
  else (if eligibleEquipment b then b.placedBasis - b.rehabilitation47 else 0) +
    interconnectCost b.qualifiedCapitalInterconnectionPlacedThisYear x.netWatts
def plantThreshold (x : CleanPlant) :=
  domesticThreshold x.election x.labor.began (x.technology == .offshoreWind)
def heatKwh (x : CleanPlant) := if x.chpQualified then x.usefulThermalBtu / x.heatRateBtuPerKwh else 0
def cleanWageCheck (x : CleanPlant) :=
  if x.election == .cleanInvestment then constructionPwa x.labor else fullPwa x.labor
def cleanRepairReview (x : CleanPlant) :=
  x.election == .cleanInvestment && reviewInvestmentRepairs x.labor (x.netWatts < 1000000)
def plantGenerator (x : CleanPlant) : Production.Generator :=
  ⟨x.election,x.labor.began,x.service,x.soldUnrelatedKwh+heatKwh x,
    if x.independentMeter then x.otherMeteredKwh else 0,cleanEquipmentBasis x,x.netWatts,
    cleanWageCheck x,domesticMet x.products (plantThreshold x),
    energyArea x.area x.technology x.yearBegins,.noAward,incompatibleCredit x,
    x.incrementalOrdinaryAmountsAndOwnershipVerified⟩

def plantKnown (x : CleanPlant) :=
  let emissions := x.emissions
  let rate := if x.election == .cleanOutput then emissions.actualMilligramsPerKwh else emissions.anticipatedMilligramsPerKwh
  x.incrementalOrdinaryAmountsAndOwnershipVerified && x.service.valid && x.labor.began.valid &&
    x.labor.began.stamp ≤ x.service.stamp && x.yearBegins.valid && x.yearBegins.year == 2025 &&
    x.netWatts > 0 && fundingKnown x.funding && x.basis.rehabilitation47 ≤ x.basis.placedBasis &&
    (x.technology == .storage || (emissionsKnown emissions && rate.isSome)) &&
    (!x.chpQualified || x.heatRateBtuPerKwh > 0) &&
    x.products.domesticManufacturedCost ≤ x.products.totalManufacturedCost

def cleanSiteOK (x : CleanPlant) :=
  plantKnown x && x.service.year == 2025 && (x.us || x.possession) &&
    x.evidence != .unsupported && !incompatibleCredit x && !pfeBarred x && !leasedBarred x && !materialBarred x
def outputEligible (x : CleanPlant) :=
  cleanSiteOK x && x.election == .cleanOutput && x.technology != .storage &&
    x.emissions.actualMilligramsPerKwh.any (· ≤ 0)
def investmentEligible (x : CleanPlant) :=
  cleanSiteOK x && x.election == .cleanInvestment && x.service.stamp ≥ x.yearBegins.stamp &&
    (if x.technology == .storage then x.basis.storageQualified48c6
     else x.emissions.anticipatedMilligramsPerKwh.any (· ≤ 0))
def capacityEligible (x : CleanPlant) :=
  investmentEligible x && x.technology != .storage && !x.emissions.combustionOrGasification &&
    x.award.allocationReceived.any (fun d => d.year == 2025)

def adjustedPlantAmount (x : CleanPlant) (base : Nat) :=
  let p := plantGenerator x
  DRD.ratio (directPayPct x.products p.domesticCertified p.netWattsAC p.began) 100 (fundedCredit x.funding base)
def cleanPTC (x : CleanPlant) :=
  if outputEligible x then adjustedPlantAmount x (Production.creditOutput (plantGenerator x)) else 0
def investmentBeforeReductions (x : CleanPlant) :=
  Production.projectPrice (plantGenerator x) +
    assignedBonus x.award x.service (capacityEligible x) x.netWatts (cleanEquipmentBasis x)
def cleanITC (x : CleanPlant) :=
  if investmentEligible x then adjustedPlantAmount x (investmentBeforeReductions x) else 0

theorem single_clean_election (x : CleanPlant) : cleanITC x = 0 ∨ cleanPTC x = 0 := by
  cases h : x.election <;> simp [cleanITC,cleanPTC,investmentEligible,outputEligible,h]

def cleanFacility (e : Production.Elect) (startDay : Nat) : CleanPlant :=
  let labor := {(recordedWork 180) with began := ⟨2025,6,startDay⟩, construction := [corrected 181]}
  let rate := EmissionTest.mk (some 0) (some 0) none false false false false false false false false true
  let b := EquipmentBasis.mk 92000 2000 true false true true false 10000 false
  let d := DomesticProducts.mk true true 41 100 true false 0 false false
  let area := EnergyLocation.mk true false false 0 0 false 0 0 false 0
  let patrons := AgriculturalCooperative.mk false 0 false 0 ⟨2026,7,1⟩ none 0 0
  ⟨e,⟨2025,1,1⟩,.solar,labor,⟨2025,10,1⟩,true,false,1000000,rate,.original,[],false,
   false,false,false,false,900000,true,100000,false,0,0,b,d,area,⟨0,100000⟩,patrons,
   discountedPower 39999,true⟩

theorem elective_pay_and_construction_dates :
    cleanPTC (cleanFacility .cleanOutput 15) = 5610 ∧
    cleanITC (cleanFacility .cleanInvestment 15) = 20000 ∧
    cleanITC (cleanFacility .cleanInvestment 16) = 15300 ∧
    interconnectCost 900 5000000 = 900 ∧
    interconnectCost 900 5000001 = 0 := by decide +kernel

end TaxLaw.BusinessCreditsLaw
