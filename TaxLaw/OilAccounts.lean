import TaxLaw.CumulativeExtraction
import TaxLaw.ShippingTaxes
namespace TaxLaw.ResourceFee
open SourceReading Procedure Merchants Lean
inductive Oil where
 | crude | finished | renewable
 deriving Repr,DecidableEq,ToJson,FromJson
def blendClass (petroleumBP : Nat) := if petroleumBP≤500 then Oil.renewable else .finished
inductive Site where
 | marine | refinery | renewReceived | renewShipped | neither
 deriving Repr,DecidableEq,ToJson,FromJson
def event (o : Oil) (imported : Bool) : Site → Bool
 | .marine => o != .finished || imported
 | .refinery => true
 | .renewReceived => o==.renewable && imported
 | .renewShipped => o==.renewable
 | .neither => false
def mayResume (cash : Nat) (repaymentOrPurpose : Bool) :=
 100*cash≤95*54875000 || repaymentOrPurpose
def shallStop (cash : Nat) (treasurerApproved repaymentOrPurpose : Bool) :=
 cash==54875000 && treasurerApproved && !repaymentOrPurpose
theorem trigger_separated (n : Nat) (t purpose : Bool) (h : shallStop n t purpose) :
 mayResume n purpose=false := by simp [shallStop] at h; simp [mayResume,h.1.1,h.2]
structure Receipt where
 day : Date
 category : Oil
 siteInCa : Site
 fromOutsideCalifornia : Bool
 watersPresumptionRebutted : Bool
 sameFeePaidOrValidPriorCollectionPresumption : Bool
 usTaxableEvent : Bool
 usPriorFederalTax : Bool
 eligibleUSSpillCreditCents : Nat
 wholeGallons : Nat
 allOtherExemptionsAndSuspensionVerified : Bool
 deriving Repr,ToJson,FromJson
def prevention (x : Receipt) :=
 event x.category x.fromOutsideCalifornia x.siteInCa && !x.watersPresumptionRebutted &&
 !x.sameFeePaidOrValidPriorCollectionPresumption
def usAmount (x : Receipt) :=
 10*SpecialExcise.charge42 ⟨x.usTaxableEvent,x.usPriorFederalTax,x.wholeGallons,x.eligibleUSSpillCreditCents⟩
def caAmount (x : Receipt) :=
 if prevention x then x.wholeGallons*(if x.day.month≤6 then 94 else 96) else 0
theorem state_rebuttal (x : Receipt) :
 let v := {x with watersPresumptionRebutted:=true}
 caAmount v=0 ∧ usAmount v=usAmount x := by simp [caAmount,prevention,usAmount]
structure Spill where
 usUnits : Nat
 caPreventionUnits : Nat
 caResponseUnits : Nat
 total420thsCent : Nat
 deriving Repr,DecidableEq,ToJson
def combined (x : Receipt) : Except String Spill := do
 if !x.day.valid2025 || !x.allOtherExemptionsAndSuspensionVerified then
   throw "Check chargeable oil, California receipt and history, federal applicability, credits and state response suspension."
 return ⟨usAmount x,caAmount x,0,usAmount x+caAmount x⟩
def received (july rebut : Bool) : Receipt :=
 ⟨if july then ⟨2025,7,1⟩ else ⟨2025,6,30⟩,.crude,.refinery,false,rebut,false,true,false,0,42000,true⟩
def supplement_46001 : Article "CA:46001" :=
  ⟨CivicProperty.institution "Oil Spill Response, Prevention, and Administration Fees Law."⟩
def emergency_46001_5 : Article "CA:46001.5" :=
  ⟨onFacts (fun q : Bool × Bool =>
    let (pursuantSB861OrAB148,emergencyRule) := q
    pursuantSB861OrAB148 && emergencyRule)⟩
def incorporation_46002 : Article "CA:46002" :=
  ⟨CivicProperty.institution "Government Code Chapter 7.4 and this part govern collection and administration."⟩
def construction_46003 : Article "CA:46003" :=
  ⟨Utilities.meaning_38102.rule⟩
def previous_46005 : Article "CA:46005" :=
  ⟨onFacts (fun q : Bool × Bool =>
    let (earlierProceedingOrRight,conformingProceduresPossible) := q
    (earlierProceedingOrRight,conformingProceduresPossible))⟩
def appointment_46006 : Article "CA:46006" :=
  ⟨onFacts (fun governor8670_4 : Bool => governor8670_4)⟩
def barge_46007 : Article "CA:46007" :=
  ⟨onFacts (fun q : Bool × Bool =>
    let (listedCommercialCargo,powered) := q
    listedCommercialCargo && !powered)⟩
def barrels_46008 : Article "CA:46008" :=
  ⟨onFacts (fun gallons : Nat => (gallons/42,gallons%42))⟩
def agency_46009 : Article "CA:46009" :=
  ⟨Utilities.authority_40005.rule⟩
def crude_46010 : Article "CA:46010" :=
  ⟨onFacts (fun q : Bool × Bool × Bool =>
    let (naturalOrUnrefined,condOrNaturalGasoline,statutoryThinningSubstance) := q
    naturalOrUnrefined || condOrNaturalGasoline || statutoryThinningSubstance)⟩
def facility_46011 : Article "CA:46011" :=
  ⟨onFacts (fun q : Bool × Bool × Bool × Bool × Bool × Bool × Nat × Nat =>
    let (watersOrPotentialImpact,listedInstallation,excludedVessel,healthOwner,smallDock,specifiedSite,maximumSingleTank,usableTotal) := q
    watersOrPotentialImpact && listedInstallation && !(excludedVessel || healthOwner || smallDock || (specifiedSite && (maximumSingleTank≤20000 || usableTotal≤75000))))⟩
def funded_46012 : Article "CA:46012" :=
  ⟨onFacts (fun q : Nat × Nat =>
    let (cash,security) := q
    (54875000-cash,54875000-security))⟩
def subject_46013 : Article "CA:46013" :=
  ⟨onFacts (fun q : Bool × Bool =>
    let (gov8670_40,gov8670_48) := q
    gov8670_40 || gov8670_48)⟩
def terminal_46017 : Article "CA:46017" :=
  ⟨onFacts (fun q : Bool × Bool × Bool =>
    let (qualifyingTransfers,affiliatedPiping,notIntegralTank) := q
    qualifyingTransfers || (affiliatedPiping && notIntegralTank))⟩
def persons_46020 : Article "CA:46020" :=
  ⟨onFacts (fun q : Bool × Bool =>
    let (individualOrListedPrivateBody,governmentCorporation) := q
    individualOrListedPrivateBody || governmentCorporation)⟩
def product_46021 : Article "CA:46021" :=
  ⟨onFacts (fun q : Bool × Bool × Nat =>
    let (qualifyingLiquidProcessedHydrocarbon,renewableBlend,petroleumBP) := q
    qualifyingLiquidProcessedHydrocarbon || (renewableBlend && blendClass petroleumBP==Oil.finished))⟩
def pipeline_46022 : Article "CA:46022" :=
  ⟨onFacts (fun q : Bool × Bool =>
    let (pipeline,everTransportsCrudeOrProduct) := q
    pipeline && everTransportsCrudeOrProduct)⟩
def refinery_46023 : Article "CA:46023" :=
  ⟨onFacts (fun q : Bool × Bool =>
    let (facility,crudeRefinedToListedOutput) := q
    facility && crudeRefinedToListedOutput)⟩
def renewable_46024 : Article "CA:46024" :=
  ⟨onFacts (fun q : Bool × Nat =>
    let (renewableResourceFuelOrBlendableLiquid,petroleumBP) := q
    renewableResourceFuelOrBlendableLiquid && blendClass petroleumBP==Oil.renewable)⟩
def shipment_46025 : Article "CA:46025" :=
  ⟨onFacts (fun q : Bool × Bool =>
    let (physicalTransferOut,evaporatedLostDestroyed) := q
    physicalTransferOut && !evaporatedLostDestroyed)⟩
def waters_46027 : Article "CA:46027" :=
  ⟨onFacts (fun q : Bool × Bool × Bool =>
    let (withinState,surface,ground) := q
    withinState && surface && !ground)⟩
def tanker_46028 : Article "CA:46028" :=
  ⟨onFacts (fun q : Bool × Bool × Bool =>
    let (powered,waterborne,constructedOrAdaptedBulkCommercialOil) := q
    powered && waterborne && constructedOrAdaptedBulkCommercialOil)⟩
def vessel_46029 : Article "CA:46029" :=
  ⟨onFacts (fun q : Bool × Bool =>
    let (barge,tanker) := q
    barge || tanker)⟩
def bothFees_46051 : Article "CA:46051" :=
  ⟨onFacts combined⟩
def bothFees_46052 : Article "CA:46052" :=
  ⟨onFacts combined⟩
def debt_46053 : Article "CA:46053" :=
  ⟨onFacts (fun q : Nat × Nat =>
    let (operatorCollected,remitted) := q
    operatorCollected-remitted)⟩
def trigger_46054 : Article "CA:46054" :=
  ⟨onFacts (fun q : Bool × Nat × Bool × Bool × Bool × Bool × Date =>
    let (consultedAndDetermined,cash,approved,repaymentOrNeed,currentlySuspended,directedResumption,notified) := q
    (consultedAndDetermined && shallStop cash approved repaymentOrNeed,currentlySuspended && consultedAndDetermined && mayResume cash repaymentOrNeed && directedResumption,following notified 1))⟩
def registration_46101 : Article "CA:46101" :=
  ⟨onFacts (fun q : Bool × Bool × Bool =>
    let (refineryOrTerminal,pipelineSpecifiedImportOrExport,renewableReceiptOrProduction) := q
    (refineryOrTerminal || pipelineSpecifiedImportOrExport,refineryOrTerminal || renewableReceiptOrProduction))⟩
end TaxLaw.ResourceFee
