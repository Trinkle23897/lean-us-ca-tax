import TaxLaw.PublicPurpose
namespace TaxLaw.GoodsLaw
open Lean
open California (Date)
open Shops (Product)
inductive Utility where
   | telephone | telegraph | transmission | distribution | poleTowerOrConduitOfThese | other
   deriving Repr,DecidableEq,ToJson,FromJson
structure Fixture where
   fixtureLeased : Bool
   lessorMayRemoveOnBreachOrTermination : Bool
   sameLessorOfRealty : Bool
   deriving Repr,ToJson,FromJson
def onLease (x : Fixture) := x.fixtureLeased && x.lessorMayRemoveOnBreachOrTermination && !x.sameLessorOfRealty
theorem removable (x : Fixture) (v : Bool) :
   some (onLease x) = some v ↔ Identifies
    (x.fixtureLeased ∧ x.lessorMayRemoveOnBreachOrTermination ∧ ¬x.sameLessorOfRealty) v := by
   apply answers; simp [onLease,and_assoc]
def excludesLine (g : Utility) := g != .other
theorem utility_priority (x : Utility) (v : Bool) :
    some (excludesLine x) = some v ↔ Identifies
     (x ∈ [Utility.telephone,.telegraph,.transmission,.distribution,.poleTowerOrConduitOfThese]) v := by
    apply answers; cases x <;> simp [excludesLine]

structure SoftwareOrder where
   date : Date
   item : Product
   computerProgramOrSubdivisionExcludingControlledManufacturingMachines : Bool
   codedInstructionsForProgrammableComputerOrAutomaticDataProcessor : Bool
   workTransferOrLeaseAndStatutoryMediaOrAssociatedManuals : Bool
   deriving Repr,ToJson,FromJson
def inEdition (newer : Bool) (t : Date) :=
   t.valid && 2025 ≤ t.year && (newer == decide (t.year ≥ 2027))
def customBase (newer : Bool) (x : SoftwareOrder) :=
   if !inEdition newer x.date || x.item.separatelyStatedSpecialModificationCents > x.item.totalCents then none
   else let form := if newer then x.codedInstructionsForProgrammableComputerOrAutomaticDataProcessor
                     else x.computerProgramOrSubdivisionExcludingControlledManufacturingMachines
        some (if x.workTransferOrLeaseAndStatutoryMediaOrAssociatedManuals && form then Shops.custom x.item else 0)
def SpecialOrder (b : Bool) (x : SoftwareOrder) :=
   x.item.content = .software ∧ ¬x.item.basicOperational ∧
   x.workTransferOrLeaseAndStatutoryMediaOrAssociatedManuals ∧
   ((b ∧ x.codedInstructionsForProgrammableComputerOrAutomaticDataProcessor) ∨
     (¬b ∧ x.computerProgramOrSubdivisionExcludingControlledManufacturingMachines))
def OneOrModification (q : Product) (n : Nat) :=
    if q.singleSpecialOrder && !q.prewrittenForGeneralOrRepeatedSaleIncludingCombination
     then n = q.totalCents else n = q.separatelyStatedSpecialModificationCents
theorem prewritten_only_changes (b : Bool) (x : SoftwareOrder) (v : Nat) :
    customBase b x = some v ↔ inEdition b x.date ∧
     x.item.separatelyStatedSpecialModificationCents ≤ x.item.totalCents ∧
      ((SpecialOrder b x ∧ OneOrModification x.item v) ∨ (¬SpecialOrder b x ∧ v = 0)) := by
   cases b <;> simp [customBase,Shops.custom,Shops.ready,OneOrModification,SpecialOrder] <;> grind
def SpecifiedDigital (x : Product) :=
   x.content = .software ∧ x.prewrittenForGeneralOrRepeatedSaleIncludingCombination ∧
    (x.access.carriedOnPhysicalStorage ∨ x.access.obtainedElectronicallyUsable ∨
                  x.access.vendorOrThirdPartyServerPaidAccess)
theorem electronic_catalog (x : Product) : Shops.digital x ↔ SpecifiedDigital x := by
  simp [Shops.digital,Shops.ready,Shops.onLine,SpecifiedDigital];grind
end TaxLaw.GoodsLaw
