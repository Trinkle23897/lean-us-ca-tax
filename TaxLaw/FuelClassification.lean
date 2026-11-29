import TaxLaw.FuelNetwork
namespace TaxLaw.FuelSale
open SourceReading Procedure Merchants Lean
inductive BusUse where
 | publicTransit (districtAuthorityCityOrCountyOwns localSelfOrWhollyOwnedNonprofit : Bool)
 | privateTransit (servingAuthorizedPublicAgreement generalFranchise : Bool) (agreementDay : Date)
 | passengerStage (puc localOrCloseCitiesExclusively compensation : Bool) (oneWayFeet : Nat)
 | cityCommon (fixedOrRegular withinOneCityLines outsideStageJurisdictionByReason : Bool)
    (withinOneCity total : Nat)
 | schoolAuthority (ownsLeasesOperates forPupils : Bool)
 | privateSchoolService (schoolAuthorityAgreement forPupilsWhileServing : Bool) (agreementDay : Date)
 | other
def includedBus : BusUse → Bool
 | .publicTransit publicAgency operates => publicAgency && operates
 | .privateTransit service franchise d => service && !franchise && d.valid && d.stamp > 19790101
 | .passengerStage puc localOnly paid feet => puc && localOnly && paid && feet ≤ 50*5280
 | .cityCommon fixed place outside n total => fixed && place && outside && total > 0 &&
    n ≤ total && 98*total ≤ 100*n
 | .schoolAuthority controls pupils => controls && pupils
 | .privateSchoolService agreement service d => agreement && service && d.valid && d.stamp > 19840930
 | .other => false
def exemptBus (charterPartyIncludingStatutoryExtensions : Bool) (x : BusUse) :=
 !charterPartyIncludingStatutoryExtensions && includedBus x
theorem charter_excluded (x : BusUse) : exemptBus true x = false := by simp [exemptBus]
theorem passenger_line (feet : Nat) :
 exemptBus false (.passengerStage true true true feet) = true ↔ feet ≤ 264000 := by
 simp [exemptBus,includedBus]
def govQualifies (state politicalSubdivision busesOnly : Bool) :=
 state || (politicalSubdivision && !busesOnly)
def govNeedsLicenseAndReturn (gov boughtPaidFromSupplierOrRetail onlyCAHighwayDiesel : Bool) :=
 gov && !(boughtPaidFromSupplierOrRetail && onlyCAHighwayDiesel)
def converted (differentLiquid outsideSystem soldDeliveredOrRepresentedAsFuel : Bool) :=
 differentLiquid && outsideSystem && soldDeliveredOrRepresentedAsFuel
def qualifiesForDyed (licensed controlsVehicle fillsTank allowedUnder48_4082_4 : Bool) :=
 licensed && controlsVehicle && fillsTank && allowedUnder48_4082_4
def dieselFueler (qualifiedDriver controlsVehicle fillsTank sellsRefunded sellsDyedOrUntaxedIntoTank : Bool) :=
 (!qualifiedDriver && controlsVehicle && fillsTank) || sellsRefunded || sellsDyedOrUntaxedIntoTank
theorem qualified_sale_still_counts (a b c : Bool) : dieselFueler true a b true c := by simp [dieselFueler]
def motorFuel (gasoline aviation jet diesel kerosene lpg ng alcohol racing : Bool) :=
 (gasoline || aviation) && !(jet || diesel || kerosene || lpg || ng || alcohol || racing)
def gasohol (gasolineAndAlcohol : Bool) (gas total : Nat) :=
 gasolineAndAlcohol && gas≤total && 15*total < 100*gas
theorem gasohol_boundary (k : Nat) : gasohol true (15*k) (100*k) = false := by
 simp [gasohol]; omega
def alcohol_7304 : Article "CA:7304" :=
  ⟨onFacts (fun q : Bool × Bool =>
    let (ethanol,methanol) := q
    ethanol || methanol)⟩
def aviation_7306 : Article "CA:7306" :=
  ⟨onFacts (fun q : Bool × Bool =>
    let (specialGrade,suitableReciprocatingAircraft) := q
    specialGrade && suitableReciprocatingAircraft)⟩
def blended_7307 : Article "CA:7307" :=
  ⟨onFacts (fun q : Bool × Bool × Bool × Bool =>
    let (taxedWithUntaxed,different,outside,heldOut) := q
    taxedWithUntaxed || converted different outside heldOut)⟩
def blender_7308 : Article "CA:7308" :=
  ⟨onFacts (fun q : Bool × Bool =>
    let (makesOrConvertsBlend,outside) := q
    makesOrConvertsBlend && outside)⟩
def blender_60012 : Article "CA:60012" :=
  ⟨blender_7308.rule⟩
def finished_7313 : Article "CA:7313" :=
  ⟨onFacts (fun q : Bool × Bool =>
    let (known,soldAsGasoline) := q
    known || soldAsGasoline)⟩
def gasolineClass_7316 : Article "CA:7316" :=
  ⟨onFacts (fun q : Bool × Bool =>
    let (finished,blendstock) := q
    finished || blendstock)⟩
def component_7317 : Article "CA:7317" :=
  ⟨onFacts (fun q : Bool × Bool =>
    let (petroleumProduct,inGasoline) := q
    petroleumProduct && inGasoline)⟩
def alcoholBlend_7318 : Article "CA:7318" :=
  ⟨onFacts (fun q : Bool × Nat × Nat =>
    let (mix,gas,total) := q
    gasohol mix gas total)⟩
def fueler_7320 : Article "CA:7320" :=
  ⟨onFacts (fun q : Bool × Bool × Bool × Bool =>
    let (controls,fills,refundSale,sellsUntaxedIntoTank) := q
    dieselFueler false controls fills refundSale sellsUntaxedIntoTank)⟩
def industrial_7322 : Article "CA:7322" :=
  ⟨onFacts (fun q : Bool × Bool =>
    let (receivesBlendstockByBulk,ownUseMakesOtherThanFinished) := q
    receivesBlendstockByBulk && ownUseMakesOtherThanFinished)⟩
def licensedIndustrial_7323 : Article "CA:7323" :=
  ⟨onFacts (fun q : Bool × Bool =>
    let (industrial,licensed7460) := q
    industrial && licensed7460)⟩
def covered_7326 : Article "CA:7326" :=
  ⟨onFacts (fun q : Bool × Bool × Bool × Bool × Bool × Bool × Bool × Bool × Bool =>
    let (gas,aviation,jet,diesel,kerosene,lpg,ng,alcohol,racing) := q
    motorFuel gas aviation jet diesel kerosene lpg ng alcohol racing)⟩
def agency_60014 : Article "CA:60014" :=
  ⟨CivicProperty.institution "California Department of Tax and Fee Administration"⟩
def covered_60022 : Article "CA:60022" :=
  ⟨onFacts (fun q : Bool × Bool × Bool × Bool × Bool × Bool × Bool =>
    let (commonlyOrCommerciallyKnownOrSoldAsSuitable,practicallyAndCommerciallyFitWithoutProcessing,kerosene,gasoline,lpg,ng,alcohol) := q
    (commonlyOrCommerciallyKnownOrSoldAsSuitable || practicallyAndCommerciallyFitWithoutProcessing) && !(kerosene || gasoline || lpg || ng || alcohol))⟩
def blended_60023 : Article "CA:60023" :=
  ⟨onFacts (fun q : Bool × Bool × Bool × Bool × Bool =>
    let (taxedWithUntaxed,dyedException,different,outside,heldOut) := q
    (taxedWithUntaxed && !dyedException) || converted different outside heldOut)⟩
def colorless_60024 : Article "CA:60024" :=
  ⟨onFacts (fun revealsOnlyUponSpecialTest : Bool => revealsOnlyUponSpecialTest)⟩
def highway_60027 : Article "CA:60027" :=
  ⟨onFacts (fun q : Bool × Bool × Bool × Bool =>
    let (licensed,controlsVehicle,fillsTank,allowedIRS) := q
    qualifiesForDyed licensed controlsVehicle fillsTank allowedIRS)⟩
def dyed_60031 : Article "CA:60031" :=
  ⟨onFacts (fun q : Bool × Bool =>
    let (dyedUnderEPAOrIRS,destinedForNontaxableOffHighway) := q
    dyedUnderEPAOrIRS && destinedForNontaxableOffHighway)⟩
def undyed_60032 : Article "CA:60032" :=
  ⟨onFacts (fun q : Bool × Bool =>
    let (epaRequired,irsRequired) := q
    !(epaRequired || irsRequired))⟩
def fueler_60034 : Article "CA:60034" :=
  ⟨onFacts (fun q : Bool × Bool × Bool × Bool × Bool =>
    let (qualifiedDriver,controls,fills,refundSale,sellsDyedOrUntaxedIntoTank) := q
    dieselFueler qualifiedDriver controls fills refundSale sellsDyedOrUntaxedIntoTank)⟩
def ultimateSeller_60036 : Article "CA:60036" :=
  ⟨onFacts (fun q : Bool × Bool × Bool =>
    let (sellsUndyedToUser,farmingOnFarm,exemptBusUse) := q
    sellsUndyedToUser && (farmingOnFarm || exemptBusUse))⟩
def ultimateBuyer_60037 : Article "CA:60037" :=
  ⟨onFacts (fun q : Bool × Bool =>
    let (farmUseForFarming,exemptOperatorInExemptService) := q
    farmUseForFarming || exemptOperatorInExemptService)⟩
def registeredVendor_60038 : Article "CA:60038" :=
  ⟨onFacts (fun licensed60151 : Bool => licensed60151)⟩
def bus_60039 : Article "CA:60039" :=
  ⟨onFacts (fun q : Bool × BusUse =>
    let (charter,x) := q
    exemptBus charter x)⟩
def busOperator_60040 : Article "CA:60040" :=
  ⟨onFacts (fun q : Bool × BusUse × Bool =>
    let (charter,x,ownsOperatesControls) := q
    exemptBus charter x && ownsOperatesControls)⟩
def government_60043 : Article "CA:60043" :=
  ⟨onFacts (fun q : Bool × Bool × Bool × Bool × Bool =>
    let (state,politicalSubdivision,onlyBus,boughtPaid,onlyCAHighway) := q
    let g := govQualifies state politicalSubdivision onlyBus
    (g, govNeedsLicenseAndReturn g boughtPaid onlyCAHighway))⟩
def retailer_60044 : Article "CA:60044" :=
  ⟨onFacts (fun q : Bool × Bool × Bool =>
    let (soldToOperator,deliveredHereIntoStorageOrHighwayTank,collectsTaxAtSale) := q
    soldToOperator && deliveredHereIntoStorageOrHighwayTank && collectsTaxAtSale)⟩
end TaxLaw.FuelSale
