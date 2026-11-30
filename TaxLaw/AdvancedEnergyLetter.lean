import TaxLaw.IndustrialCertificates

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw

inductive FactoryOutput where
  | renewableEnergyEquipment | fuelCellStorageOrMicroturbine | modernGrid
  | carbonOxide | renewableFuelProcessing | lowCarbonFuelProcessing
  | conservation | electricOrFuelCellVehicle | vehicleInputs | charging
  | heavyHybrid (pounds : Nat) | secretaryRecognized | other
  deriving Repr, DecidableEq, ToJson, FromJson

inductive FactoryUpgrade where
  | lowCarbonHeat | carbonEquipment | efficiencyAndWaste | otherApproved | unsupported
  deriving Repr, DecidableEq, ToJson, FromJson

inductive AdvancedPurpose where
  | manufactureOrRecycle (output : FactoryOutput)
  | reEquip (upgrade : FactoryUpgrade) (reductionBps : Nat)
  | criticalProcessingRefiningOrRecycling (defined7002 : Bool)
  deriving Repr, DecidableEq, ToJson, FromJson

def acceptedOutput : FactoryOutput → Bool
  | .heavyHybrid n => decide (n ≥ 14000)
  | .other => false
  | _ => true
def acceptedPurpose : AdvancedPurpose → Bool
  | .manufactureOrRecycle o => acceptedOutput o
  | .reEquip u b => u != .unsupported && b ≥ 2000
  | .criticalProcessingRefiningOrRecycling b => b

structure FactoryInterest where
  award : ProjectAward
  iraProgram : Bool
  commerciallyViable : Bool
  industrialFacility : Bool
  goal : AdvancedPurpose
  refiningBlendingNonrenewableTransport : Bool
  necessary : Bool
  tangiblePersonal : Bool
  integralNonbuildingProperty : Bool
  investmentAlsoCredited48A48B48or48E45Q45V : Bool
  sameFacilityClaims45X : Bool
  materiallyDifferentLocation : Bool
  tract : EnergyLocation
  priorProjectInTractBeforeIRA : Bool
  initialPwaToEnergy : Bool
  finalPwaToEnergy : Bool
  labor : LaborCompliance
  deriving Repr, ToJson, FromJson

def inReservedTract (x : FactoryInterest) :=
  (retiredCoalArea x.tract || x.tract.adjoinsQualifyingCoalTract) && !x.priorProjectInTractBeforeIRA
def factoryPwa (x : FactoryInterest) :=
  x.initialPwaToEnergy && x.finalPwaToEnergy && constructionPwa x.labor
def factoryRate (x : FactoryInterest) := if !x.iraProgram || factoryPwa x then 30 else 6
def duplicateFactoryCredit (x : FactoryInterest) :=
  x.investmentAlsoCredited48A48B48or48E45Q45V || x.sameFacilityClaims45X

-- Notice 2023-44 uses the allocation letter for the opening date.
-- Earlier-than-certification placement also requires separate confirmation
-- under the terms of the actual surviving award.
def modernAward (p : ProjectAward) :=
  p.timelySurvivingAgencyAward && p.submitted.stamp ≤ p.accepted.stamp &&
    byAnniversary p.accepted p.evidenceFiled 24 && p.evidenceFiled.stamp ≤ p.certificationIssued.stamp &&
    p.accepted.stamp ≤ p.placed.stamp && p.placed.stamp ≤ p.assetService.stamp &&
    (ISO.afterMonths p.certificationIssued 24).valid &&
    p.placed.stamp ≤ (ISO.afterMonths p.certificationIssued 24).stamp &&
    approvedNotice p
def factoryCert (x : FactoryInterest) :=
  if x.iraProgram then modernAward x.award && !x.materiallyDifferentLocation
  else authorizedProject x.award && limitsMet x.award 1 3
def factoryKnown (x : FactoryInterest) :=
  awardKnown x.award && x.labor.began.valid && x.labor.began.stamp ≤ x.award.assetService.stamp &&
    x.award.disallowedFinancingBasis == 0 &&
    (!x.iraProgram || x.award.submitted.stamp ≥ 20220816)
def factoryEligible (x : FactoryInterest) :=
  factoryKnown x && factoryCert x && x.award.assetService.valid2025 && x.award.depreciable &&
    x.commerciallyViable && x.industrialFacility && acceptedPurpose x.goal &&
    !x.refiningBlendingNonrenewableTransport && x.necessary &&
    (x.tangiblePersonal || x.integralNonbuildingProperty) && !duplicateFactoryCredit x
def factoryCredit (x : FactoryInterest) :=
  if factoryEligible x then certifiedAmount x.award (factoryRate x) else 0

def plantLetter (cut : Nat) : FactoryInterest :=
  let p := {testAward with
    submitted := ⟨2023,12,1⟩,accepted := ⟨2024,3,29⟩,
    evidenceFiled := ⟨2024,4,3⟩,certificationIssued := ⟨2024,8,1⟩,disallowedFinancingBasis := 0}
  let t := EnergyLocation.mk false false false 0 0 false 0 0 true 0
  ⟨p,true,true,true,.reEquip .lowCarbonHeat cut,false,true,true,false,false,false,false,t,
    false,true,true,recordedWork 180⟩

theorem factory_credit_edges :
    let x := plantLetter 2000
    factoryCredit (plantLetter 1999) = 0 ∧ factoryCredit x = 54000 ∧
    factoryCredit {x with finalPwaToEnergy := false} = 10800 ∧
    factoryCredit {x with sameFacilityClaims45X := true} = 0 ∧
    factoryCredit {x with award := {x.award with noticeOfService := some ⟨2026,8,2⟩}} = 0 ∧
    factoryCredit {x with award := {x.award with noticeOfService := some ⟨2026,8,1⟩}} = 54000 := by decide +kernel
end TaxLaw.BusinessCreditsLaw
