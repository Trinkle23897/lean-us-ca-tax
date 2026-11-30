import TaxLaw.AdvancedEnergyLetter
import TaxLaw.GasAwardRound

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

def factoryRows (x : FactoryInterest) : CreditRows :=
  let p := x.award
  let ok := factoryKnown x
  let live := factoryEligible x
  let n := factoryCredit x
  let basis := eligibleBasis p
  let old := ok && !x.iraProgram
  let current := ok && x.iraProgram
  let make := match x.goal with | .manufactureOrRecycle _ => true | _ => false
  let modernize := match x.goal with | .reEquip .. => true | _ => false
  let reduction := match x.goal with | .reEquip _ b => b | _ => 0
  let heavy := match x.goal with | .manufactureOrRecycle (.heavyHybrid b) => b | _ => 0
  let minerals := x.goal == .criticalProcessingRefiningOrRecycling true
  let bonus := live && x.iraProgram && factoryPwa x
  let manufacturing := fun (o : FactoryOutput) => [money (live && x.goal == .manufactureOrRecycle o) basis]
  let installed := fun (i : FactoryUpgrade) => [money (live && x.goal == .reEquip i reduction) basis]
  let dateLine := fun (b : Bool) (a : California.Date) => [clause b False (CreditEffect.date a)]
  let say := fun (b : Bool) (s : String) => [note b s]
  let equipment := fun (b : Bool) => [money (live && b) basis]
  [[money ok n,requireReview (!ok) "Verify eligibility, agency dates, project scope, labor and prior credit basis."],
   equipment true,
   [money live p.basisTakenAsProgress,note live "Remove previously claimed progress amounts."],
   [money ok (investmentLeft p)],
   say live "Qualifying industrial or manufacturing project.",
   equipment make,
   manufacturing .renewableEnergyEquipment,manufacturing .fuelCellStorageOrMicroturbine,
   manufacturing .modernGrid,manufacturing .carbonOxide,
   equipment (x.goal == .manufactureOrRecycle .renewableFuelProcessing || x.goal == .manufactureOrRecycle .lowCarbonFuelProcessing),
   manufacturing .renewableFuelProcessing,manufacturing .lowCarbonFuelProcessing,
   manufacturing .conservation, manufacturing .electricOrFuelCellVehicle,
   manufacturing .vehicleInputs,manufacturing .charging,
   [money (live && heavy ≥ 14000) basis,money (ok && heavy > 0 && heavy < 14000) 0],
   manufacturing .secretaryRecognized,
   [rateWhen (ok && modernize) reduction,money (ok && modernize && reduction < 2000) 0],
   installed .lowCarbonHeat,installed .carbonEquipment,installed .efficiencyAndWaste,installed .otherApproved,
   equipment minerals,
   [money x.refiningBlendingNonrenewableTransport 0],
   equipment true, equipment x.necessary, equipment make, equipment modernize, equipment minerals,
   equipment (x.tangiblePersonal || x.integralNonbuildingProperty),
   equipment x.tangiblePersonal,equipment x.integralNonbuildingProperty,equipment p.depreciable,
   say old "Original advanced energy allocation program.",
   [money old 2300000000],
   dateLine old p.submitted,
   dateLine old (ISO.afterMonths p.accepted 12),
   dateLine old (ISO.afterMonths p.certificationIssued 36),
   say ok "DOE and Treasury select projects.",
   [money (!x.commerciallyViable) 0],
   say ok "Assess competitive selection criteria.",
   say ok "Domestic employment.",
   say ok "Prevention or reduction of pollution and greenhouse gases.",
   say ok "Innovation and commercial deployment.",
   say ok "Levelized energy or storage costs.",
   say ok "Time from certification to completion.",
   say old "Review of approved projects within four years of enactment.",
   say old "Treasury may reallocate authority.",
   say old "Insufficient qualifying applications.",
   say old "Revoked certifications.",
   say old "Apply published reallocation procedures.",
   say old "Disclose award amount and recipient.",
   say current "Additional 2022 program.",
   [money current 10000000000,money (current && !inReservedTract x) 6000000000,
    note current "National ceiling and ceiling for investments outside designated tracts."],
   say (current && inReservedTract x) "Qualifying coal tract or adjoining tract.",
   say (current && x.priorProjectInTractBeforeIRA) "Earlier §48C award in the tract disqualifies it from the reserve.",
   dateLine current p.submitted,
   dateLine current (ISO.afterMonths p.accepted 24),
   [clause current False (.date (ISO.afterMonths p.certificationIssued 24)),
    money (current && !approvedNotice p) 0,
    note current "Place in service and notify DOE within deadline. Revocation does not restore national authority."],
   [money (current && x.materiallyDifferentLocation) 0],
   [rateWhen (live && current && !bonus) 600],
   [rateWhen bonus 3000,note bonus "Initial and final PWA confirmations and compliant work."],
   say (current && x.labor.construction.all wageMet) "All relevant workers received prevailing wages or qualifying corrections.",
   [money current (x.labor.construction.map workerDue).sum,money current (x.labor.construction.map workerPenalty).sum],
   [rateWhen current (apprenticeRate x.labor.began),
    requireReview (current && !x.labor.recordsRatesAllContractorsAndReliefConfirmed) "Verify contractors, apprentice participation and corrected hours."],
   say current "Public identification of certified taxpayers and their allocations.",
   [money (duplicateFactoryCredit x) 0,note ok "Coordinate §§48, 48A, 48B, 48E, 45Q, 45V and the facility rule for §45X."]]

inductive IndustrialApplications where
  | advancedCoalPlant (facts : CoalProject)
  | gasificationPlant (facts : GasAward)
  | qualifiedFactory (facts : FactoryInterest)
  deriving Repr, ToJson, FromJson

def industrialPlan : IndustrialApplications → Plan CreditEffect
  | .advancedCoalPlant p => ⟨"US:48A",coalAllocationRows p ++ coalTechnologyRows p⟩
  | .gasificationPlant p => ⟨"US:48B",gasPlantRows p⟩
  | .qualifiedFactory p => ⟨"US:48C",factoryRows p⟩

abbrev plantAwardsRule := readPlan industrialPlan
theorem plantAwards_cases (k : String) (x : IndustrialApplications) (v : Judgments CreditEffect) :
    resolve (plantAwardsRule k) x = some v ↔ permits (plantAwardsRule k) x v :=
  prescribed_effect _ _ _
end TaxLaw.BusinessCreditsLaw
