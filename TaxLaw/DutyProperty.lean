import TaxLaw.MuseumAndVessel
namespace TaxLaw.CivicProperty
open SourceReading Procedure Merchants Lean
structure ToolHolding where
  supervisedEmployee : Bool
  contractorOrSelfEmployed : Bool
  requiredAsEmploymentCondition : Bool
  qualifyingHandHeldWorkToolsOrStorage : Bool
  ownedBeforeOrPersonallyPaidDuringEmployment : Bool
  suppliedAndOwnedAfterTermination : Bool
  dollars : Nat
def exemptTools (t : ToolHolding) :=
 if t.supervisedEmployee && !t.contractorOrSelfEmployed && t.requiredAsEmploymentCondition &&
    t.qualifyingHandHeldWorkToolsOrStorage && t.ownedBeforeOrPersonallyPaidDuringEmployment &&
    t.suppliedAndOwnedAfterTermination then min 50000 t.dollars else 0
theorem tools_bound (t : ToolHolding) : exemptTools t ≤ t.dollars ∧ exemptTools t ≤ 50000 := by
 unfold exemptTools; split <;> omega

def space (year : Nat) (qualifiesIntendedForFlight _delayedCanceledFailedOrDestroyed : Bool) :=
 2014≤year && year≤2029 && qualifiesIntendedForFlight
theorem launch_neutral (y : Nat) (intent : Bool) : space y intent true = space y intent false := rfl
def veteranGroup (congressionalVeteranOwner exclusiveGroupUse nonprofit noInurement : Bool) :=
 congressionalVeteranOwner && exclusiveGroupUse && nonprofit && noInurement
def longHousing (leaseMonths : Nat) (inEffect eligibleOperator onlyEligibleHousing lessor214 : Bool) :=
 leaseMonths≥35*12 && inEffect && eligibleOperator && onlyEligibleHousing && !lessor214
theorem short_lease (m : Nat) (h : m<420) (a b c d : Bool) : longHousing m a b c d = false := by
 simp [longHousing,Nat.not_le.mpr h]
def veterans : Article "CA:215" :=
  ⟨onFacts (fun q : Bool × Bool × Bool × Bool × Bool =>
    let (personal,chartered,exclusive,nonprofit,noInurement) := q
    personal && veteranGroup chartered exclusive nonprofit noInurement)⟩
def veteransVenue : Article "CA:215.1" :=
  ⟨onFacts (fun q : Bool × Bool × Bool × Bool × Bool × Bool =>
    let (chartered,exclusive,nonprofit,noInurement,charitableOrgAndUse,buildingsOrRequiredGrounds) := q
    veteranGroup chartered exclusive nonprofit noInurement && charitableOrgAndUse && buildingsOrRequiredGrounds)⟩
def protectedBingo : Article "CA:215.2" :=
  ⟨onFacts (fun q : Bool × Bool × Bool × Bool =>
    let (qualifiedOwner,primaryUse,bingo326point5,exclusivelyCharitableProceeds) := q
    qualifiedOwner && primaryUse && bingo326point5 && exclusivelyCharitableProceeds)⟩
def programming : Article "CA:215.5" :=
  ⟨onFacts (fun q : Bool × Bool × Bool × Bool × Bool =>
    let (nonprofitEducationalTvCorpNoPaidAds,nonprofitNoncommercialAmOrFmEduOrg,onlyProgramProduction,personalOwnedOrLeasedExclusiveUse,noInurement) := q
    (nonprofitEducationalTvCorpNoPaidAds || nonprofitNoncommercialAmOrFmEduOrg) &&
    onlyProgramProduction && personalOwnedOrLeasedExclusiveUse && noInurement)⟩
def blindStand : Article "CA:216" :=
  ⟨onFacts (fun q : Bool × Nat =>
    let (licensedQualifyingBlindOperator,inventoryValue) := q
    if licensedQualifyingBlindOperator then min 1500 inventoryValue else 0)⟩
def nursery : Article "CA:221" :=
  ⟨onFacts (fun q : Bool × Bool × Bool × Bool =>
    let (approvedGroupLicense,workingParentCare,preschoolInstruction,parentingAndChildEducation) := q
    approvedGroupLicense && (workingParentCare || preschoolInstruction || parentingAndChildEducation))⟩
def zoo : Article "CA:222" :=
  ⟨onFacts (fun q : Bool × Bool × Bool =>
    let (qualifying214ZoologicalSocietyOwner,exclusiveZooOrDisplayOnPublicLand,personal) := q
    qualifying214ZoologicalSocietyOwner && exclusiveZooOrDisplayOnPublicLand && personal)⟩
def grounds : Article "CA:222.5" :=
  ⟨onFacts (fun q : Bool × Bool × Bool =>
    let (qualifying214ZooSociety,possessoryInterestPublicLand,exclusiveZooOrDisplay) := q
    qualifying214ZooSociety && possessoryInterestPublicLand && exclusiveZooOrDisplay)⟩
def personalItems : Article "CA:224" :=
  ⟨onFacts (fun q : Bool × Bool × Bool × Bool =>
    let (effectsOrFurnishings,noncommercialNoninvestmentPet,boatPlaneVehicle,connectedToBusiness) := q
    (effectsOrFurnishings || noncommercialNoninvestmentPet) && !boatPlaneVehicle && !connectedToBusiness)⟩
def trailer : Article "CA:225" :=
  ⟨onFacts (fun q : Bool × Bool × Bool =>
    let (listedTypeAnd5014Point1Plate,auxiliaryOrTowDolly,loggingDollyExclusivelyOffHighway) := q
    (listedTypeAnd5014Point1Plate || auxiliaryOrTowDolly) && !loggingDollyExclusivelyOffHighway)⟩
def television : Article "CA:225.5" :=
  ⟨onFacts (fun q : Bool × Nat × Nat =>
    let (tvNoPaidAds,operatingExpenses,publicOrDues) := q
    tvNoPaidAds && operatingExpenses≤4*publicOrDues)⟩
def computers : Article "CA:226" :=
  ⟨onFacts (fun q : Bool × Bool =>
    let (computerOrRelatedEquipment,ofSDSCCenterAtUCSD) := q
    computerOrRelatedEquipment && ofSDSCCenterAtUCSD)⟩
def governmentLease : Article "CA:231" :=
  ⟨onFacts (fun q : Bool × Bool × Bool × Bool × Bool =>
    let (statutoryGovernmentProperty,nonprofitOwnerLease,governmentExclusiveBenefit,complianceWithAAndOtherApplicableConditions,currentClearanceFiled) := q
    statutoryGovernmentProperty && nonprofitOwnerLease && governmentExclusiveBenefit &&
      complianceWithAAndOtherApplicableConditions && currentClearanceFiled)⟩
def containers : Article "CA:232" :=
  ⟨onFacts (fun q : Bool × Bool × Bool × Bool × Bool × Nat =>
    let (registeredVehicle,permanentReusable,equippedIntermodalWithoutReload,easyFillEmpty,primaryOceanCargo,cubicFeet) := q
    !registeredVehicle && permanentReusable && equippedIntermodalWithoutReload && easyFillEmpty &&
      primaryOceanCargo && cubicFeet≥1000)⟩
def seed : Article "CA:234" :=
  ⟨onFacts (fun q : Bool × Bool × Bool × Bool =>
    let (growerSeedPotatoes,heldLienForFieldPlanting,plantedByGrowerInYear,nursery) := q
    growerSeedPotatoes && heldLienForFieldPlanting && plantedByGrowerInYear && !nursery)⟩
def lesseeOwns : Article "CA:235" :=
  ⟨direct (fun p : Bool × Bool => p.1 && p.2)
    (fun (_leasedTangiblePersonal,_ownedByBankOrFinancialCorporation) => "Treat lessee as owner conclusively.")⟩
def bothInterests : Article "CA:236" :=
  ⟨onFacts (fun q : Nat × Bool × Bool × Bool × Bool =>
    let (originalOrRemainingOnTransfer,ongoing,lesseeAndOperatorQualified,solelyLowIncomeHousing,lessorQualifies214) := q
    longHousing originalOrRemainingOnTransfer ongoing lesseeAndOperatorQualified solelyLowIncomeHousing lessorQualifies214)⟩
def publicPark : Article "CA:236.5" :=
  ⟨onFacts (fun q : Nat × Bool × Bool × Bool × Bool × Bool =>
    let (originalMonths,ongoing,qualifiedFoundation,donatedLease,entireOwnershipByEnd,governmentalParkExclusivelyWithinPurpose) := q
    originalMonths≥420 && ongoing && qualifiedFoundation && donatedLease && entireOwnershipByEnd &&
    governmentalParkExclusivelyWithinPurpose)⟩
def workTools : Article "CA:241" :=
  ⟨onFacts exemptTools⟩
def aerospaceEligibility : Article "CA:242" :=
  ⟨onFacts (fun q : Nat × Bool × Bool =>
    let (year,qualifiedForFlightAndIntendedForLaunch,event) := q
    space year qualifiedForFlightAndIntendedForLaunch event)⟩
end TaxLaw.CivicProperty
