import TaxLaw.RegistrationAndFuelCases
namespace TaxLaw.RetailTransactionsLaw
open Lean
def branchesDesign : LocalCases.Branches (VehicleDesign) (Bool) where
   subject := fun x => match x with | .ordinary => false | _ => true
   overrideRule := fun x => match x with
     | .trash _ true | .railroad _ true => true
     | .machinery m => !dedicated m
     | _ => false
   elsewhere := fun _ => some (false)
   normal := fun x => some (match x with
     | .camping a b | .concrete a b => a && b
     | .trash a _ | .railroad a _ | .seedFeedFertilizerBody a => a
     | _ => true)
   exceptional := fun _ => some (false)

theorem decideDesign (x : VehicleDesign) :
   some (taxFreeArticle x) = (branchesDesign).assigned x := by
   apply Option.ext
   intro v
   rw [qualifying_vehicle_design]
   cases x <;> simp [LocalCases.Branches.assigned,branchesDesign,physicalTests,dedicated] <;> grind

def branchesTireExcise : LocalCases.Branches (TireDisposition) (Nat) where
   subject := fun x => coveredTire x
   overrideRule := fun x => exclusiveService x
   elsewhere := fun _ => some (0)
   normal := fun x => some (taxableBlocks x * (if reducedTire x.spec then 4725 else 9450))
   exceptional := fun _ => some (0)

theorem decideTireExcise (x : TireDisposition) :
   some (currentTireTax x) = (branchesTireExcise).assigned x := by
   simp [LocalCases.Branches.assigned,branchesTireExcise,currentTireTax] <;> grind

def branchesTireSpecs : LocalCases.Branches (TireSpecs) (Bool × Bool × Bool) where
   subject := fun x => x.highwayVehicleOrUsedWithOne && x.anyRubberIncludingSyntheticOrSubstitute && x.markedForHighwayUnderFederalRegulations
   overrideRule := fun x => x.exclusivelyFor4053point8
   elsewhere := fun x => some ((false,x.pneumaticWithAlternatingCordsSubstantiallyBelow90,superSingle x))
   normal := fun x => some ((true,x.pneumaticWithAlternatingCordsSubstantiallyBelow90,superSingle x))
   exceptional := fun x => some ((false,x.pneumaticWithAlternatingCordsSubstantiallyBelow90,superSingle x))

theorem decideTireSpecs (x : TireSpecs) :
   some (tireClass x) = (branchesTireSpecs).assigned x := by
   simp [LocalCases.Branches.assigned,branchesTireSpecs,tireClass,taxableTire] <;> grind

def branchesServiceSale : LocalCases.Branches (TireDisposition) (Bool) where
   subject := fun x => x.service != .other
   overrideRule := fun x => !x.soldForExclusiveUse
   elsewhere := fun _ => some (false)
   normal := fun _ => some (true)
   exceptional := fun _ => some (false)

theorem decideServiceSale (x : TireDisposition) :
   some (exclusiveService x) = (branchesServiceSale).assigned x := by
   simp [LocalCases.Branches.assigned,branchesServiceSale,exclusiveService] <;> grind

def branchesFirstParty : LocalCases.Branches (DispositionFacts) (Option (Obligor × Nat)) where
   subject := fun x => x.firstAfterProductionOrImport
   overrideRule := fun x => (taxableDisposition x.kind).isNone
   elsewhere := fun _ => some (none)
   normal := fun x => some ((taxableDisposition x.kind).map (fun party => (party,price100 x party)))
   exceptional := fun _ => some (none)

theorem decideFirstParty (x : DispositionFacts) :
   some (firstCharge x) = (branchesFirstParty).assigned x := by
   cases t : taxableDisposition x.kind <;> cases a : x.firstAfterProductionOrImport <;> simp [LocalCases.Branches.assigned,branchesFirstParty,firstCharge,payer4052,t,a]

def branchesFirstTruck : LocalCases.Branches (Sale4051) (Option TruckCharge) where
   subject := fun x => within4051 x
   overrideRule := fun x => lightOrSpecial x
   elsewhere := fun _ => some (none)
   normal := fun x => some ((payer4052 x.facts).map (taxAndCredit x))
   exceptional := fun _ => some (none)

theorem decideFirstTruck (x : Sale4051) :
   some (saleTax x) = (branchesFirstTruck).assigned x := by
   simp [LocalCases.Branches.assigned,branchesFirstTruck,saleTax] <;> grind

def branchesHighway : LocalCases.Branches (HighwayUse) (HighwayAccount) where
   subject := fun x => coveringHighwayUse x
   overrideRule := fun x => x.ownedByUnitedStates
   elsewhere := fun _ => none
   normal := fun x => (highwayTerms x.purpose).map (fun t => {highwayAmounts x t with payer:= .registrantOrPersonRequiredToRegister})
   exceptional := fun x => (highwayTerms x.purpose).map (fun t => {highwayAmounts x t with payer:= .federalOperatingAgency})

theorem decideHighway (x : HighwayUse) :
   highwayAccount x = (branchesHighway).assigned x := by
   cases a : x.ownedByUnitedStates <;> cases h : highwayTerms x.purpose <;> simp [LocalCases.Branches.assigned,branchesHighway,highwayAccount,highwayAmounts,h,a]

def branchesWeight : LocalCases.Branches (RoadWeight) (Option Nat) where
   subject := fun x => x.highwayMotorVehicle
   overrideRule := fun x => !x.customarilyUsedOrEquippedToTow
   elsewhere := fun _ => some (none)
   normal := fun x => some (some (x.equippedVehicle+x.equippedTrailer+x.combinedMaximumCustomaryLoad))
   exceptional := fun x => some (some (x.equippedVehicle+x.combinedMaximumCustomaryLoad))

theorem decideWeight (x : RoadWeight) :
   some (taxableWeight x) = (branchesWeight).assigned x := by
   simp [LocalCases.Branches.assigned,branchesWeight,taxableWeight,measuredTrailer] <;> grind

def branchesSpecialUse : LocalCases.Branches (SpecialUse) (HighwayTerms) where
   subject := fun x => (federalRoadExemption x).isSome
   overrideRule := fun x => federalRoadExemption x == some true
   elsewhere := fun _ => none
   normal := fun x => some (⟨false,if farmVehicle x then 7500 else 5000,if timber x then 75 else 100⟩)
   exceptional := fun x => some (⟨true,if farmVehicle x then 7500 else 5000,0⟩)

theorem decideSpecialUse (x : SpecialUse) :
   highwayTerms x = (branchesSpecialUse).assigned x := by
   cases h : federalRoadExemption x <;> simp [LocalCases.Branches.assigned,branchesSpecialUse,highwayTerms,h] <;> grind

def branchesGuzzler : LocalCases.Branches (Automobile) (Nat) where
   subject := fun x => manufacturedAuto x
   overrideRule := fun x => excludedAuto x
   elsewhere := fun _ => some (0)
   normal := fun x => some (SpecialExcise.gasTable x.epaModelMpgTenths)
   exceptional := fun _ => some (0)

theorem decideGuzzler (x : Automobile) :
   some (guzzler x) = (branchesGuzzler).assigned x := by
   simp [LocalCases.Branches.assigned,branchesGuzzler,guzzler] <;> grind
end TaxLaw.RetailTransactionsLaw
