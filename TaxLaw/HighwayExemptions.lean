import TaxLaw.HeavyVehicleInvoice
import TaxLaw.TribalState
namespace TaxLaw.RetailTransactionsLaw
open Lean
inductive GovernmentUse where
 | ordinary
 | stateDCOrSubdivision
 | unitedStates (substantialAvoidableBurdenAndFullUSBenefit : Bool) (secretaryAuthorized : Bool)
 | tribal (government : Tribal.Government) (activity : Tribal.FunctionTest) (stateRequirementsMet : Bool)
 deriving Repr, ToJson, FromJson

def governmentExemption : GovernmentUse → Option Bool
 | .ordinary => some false
 | .stateDCOrSubdivision => some true
 | .unitedStates found granted => some (found && granted)
 | .tribal g purpose same =>
    match Tribal.inquiry ⟨g,.chapter36D,same,purpose⟩ with
    | .review => none
    | .treatAsStateForThisPurpose => some true
    | _ => some false

theorem highway_tribal_authority (g : Tribal.Government) (f : Tribal.FunctionTest) (s : Bool) :
 governmentExemption (.tribal g f s) = some true ↔
    Tribal.resolved g = some true ∧ s ∧ Tribal.essential f := by
 have basis := Tribal.covered_purposes ⟨g,.chapter36D,s,f⟩
 unfold governmentExemption
 simp [Tribal.excise] at basis
 grind

structure SpecialUse where
 byGovernment : GovernmentUse := .ordinary
 machinery : Option MountedMachinery := none
 transitNotIntercityBus : Bool := false
 meetsHistorical6421FareTestInPrescribedPeriod : Bool := false
 qualified7701a49BloodCollector : Bool := false
 firstPeriodInService : Bool := false
 certifiedReasonableExpectation : Bool := false
 bloodUses : Nat := 0
 totalUses : Nat := 0
 registeredForFarming : Bool := false
 primarilyDirectProductionOrFarmCommodityTransport : Bool := false
 forestProductsOnlyToOrFromHarvestSite : Bool := false
 registeredToHaulHarvestedForestProducts : Bool := false
 deriving Repr, ToJson, FromJson

-- In the first period measure expected qualifying use by this
-- organization. Otherwise measure actual use during the prior period.
def bloodVehicle (s : SpecialUse) :=
 s.qualified7701a49BloodCollector && (!s.firstPeriodInService || s.certifiedReasonableExpectation) &&
 s.totalUses > 0 && s.bloodUses ≤ s.totalUses && 5*s.bloodUses ≥ 4*s.totalUses

def transitOrSpecial (s : SpecialUse) :=
 (s.transitNotIntercityBus && s.meetsHistorical6421FareTestInPrescribedPeriod) ||
 s.machinery.any dedicated || bloodVehicle s

def federalRoadExemption (s : SpecialUse) :=
 if transitOrSpecial s then some true else governmentExemption s.byGovernment

def timber (s : SpecialUse) :=
 s.forestProductsOnlyToOrFromHarvestSite && s.registeredToHaulHarvestedForestProducts

def farmVehicle (s : SpecialUse) :=
 s.registeredForFarming && s.primarilyDirectProductionOrFarmCommodityTransport

structure HighwayTerms where
 exemptFrom4481 : Bool
 mileageLimit : Nat
 percentOfOrdinaryRate : Nat
 deriving Repr, ToJson, DecidableEq

def highwayTerms (s : SpecialUse) := (federalRoadExemption s).map fun free =>
 HighwayTerms.mk free (if farmVehicle s then 7500 else 5000)
    (if free then 0 else if timber s then 75 else 100)

theorem rate_by_use (s : SpecialUse) (v : HighwayTerms) :
 highwayTerms s=some v ↔
   ((transitOrSpecial s ∧ v.exemptFrom4481) ∨
    (¬transitOrSpecial s ∧ governmentExemption s.byGovernment=some v.exemptFrom4481)) ∧
   v.mileageLimit=(if s.registeredForFarming ∧ s.primarilyDirectProductionOrFarmCommodityTransport then 7500 else 5000) ∧
   v.percentOfOrdinaryRate=(if v.exemptFrom4481 then 0
    else if s.forestProductsOnlyToOrFromHarvestSite ∧ s.registeredToHaulHarvestedForestProducts then 75 else 100) := by
 cases v
 cases a : transitOrSpecial s <;> cases b : governmentExemption s.byGovernment <;>
     simp [highwayTerms,federalRoadExemption,timber,farmVehicle,a,b] <;> grind

structure SuspendedTransfer where
 deliveredToNewOwner : Bool
 suspensionInEffect : Bool
 requiredInformationSuppliedByOldOwner : Bool
 deriving Repr, ToJson, FromJson

def transferSuspension (x : SuspendedTransfer) :=
 x.deliveredToNewOwner && x.suspensionInEffect && x.requiredInformationSuppliedByOldOwner

theorem new_owner_later_liability (x : SuspendedTransfer) (moves : Bool) :
 some (transferSuspension x)=some moves ↔
    (moves ↔ x.deliveredToNewOwner ∧ x.suspensionInEffect ∧ x.requiredInformationSuppliedByOldOwner) := by
 simp [transferSuspension];grind

def timberTruck (registeredForTimber : Bool) : SpecialUse :=
 {forestProductsOnlyToOrFromHarvestSite:=true,registeredToHaulHarvestedForestProducts:=registeredForTimber}

def bloodCollection (n : Nat) : SpecialUse :=
 {qualified7701a49BloodCollector:=true,bloodUses:=n,totalUses:=100}
end TaxLaw.RetailTransactionsLaw
