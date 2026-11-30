import TaxLaw.CrossingProceeds
import TaxLaw.IncomeOnEachSide

namespace TaxLaw.CorporateEarningsLaw
open Lean (ToJson FromJson)
open International (Mixed Divided)

inductive ActivitySite where
  | inSpace | unclaimedWater | antarctica | domesticShelf | foreignShelf | ordinary
  deriving Repr, DecidableEq, ToJson, FromJson
structure SourceActivity where
  income : Nat
  expensesAllocated : Nat
  kind : Mixed
  site : ActivitySite := .ordinary
  containers : Bool := false
  directlyRelatedServices : Bool := false
  regulatoryBasesAndNoOverride : Bool
  deriving Repr, ToJson, FromJson
def inSpaceOrOcean (x : ActivitySite) := x == .inSpace || x == .unclaimedWater || x == .antarctica
def netSplitActivity (x : SourceActivity) : Option Divided := do
  guard (x.regulatoryBasesAndNoOverride && x.expensesAllocated ≤ x.income)
  if x.kind matches .spaceOcean .. then guard (inSpaceOrOcean x.site)
  International.mixedSource (x.income-x.expensesAllocated) x.kind
def activitySourceRows (x : SourceActivity) : List Finding :=
  let r := netSplitActivity x
  let ok := r.isSome
  let v := r.getD ⟨0,0⟩
  let a := x.kind
  let us := fun t => amountIf (ok && t) v.domestic
  let cross := a matches .transport true false .. | .transport false true ..
  let transit := a matches .transport ..
  let labor := a matches .transport _ _ true ..
  let sea := a matches .spaceOcean ..
  let comms := a matches .internationalTransmission ..
  let natural := x.site == .domesticShelf || x.site == .foreignShelf
  [us true ++ amountIf ok v.foreign ++
     reviewIf (!ok) "Check §863 regulations, exclusions, production basis, special service rules, expenses and office allocation.",
   amountIf ok x.expensesAllocated,us (a matches .mixedServices ..),us (a matches .madeInventory ..),
   us (a matches .fromPossession ..),instructionIf (a matches .madeInventory ..) "Use only production activities for the mixed inventory allocation.",
   us (a matches .transport true true ..),ratioIf (ok && cross) 1 2,
   instructionIf cross "Endpoints are not both domestic.",instructionIf cross "One U.S. endpoint.",
   us cross,instructionIf labor "Check the possession-route and vessel exceptions before using 50%.",
   us (a matches .transport true false true true ..),us (a matches .transport false true true true ..),
   us (a matches .transport _ _ true _ true true),
   us transit,us (transit && !x.directlyRelatedServices),us (transit && x.directlyRelatedServices),
   us (transit && x.containers),us sea,us (a matches .spaceOcean true),
   amountIf (ok && (a matches .spaceOcean false)) v.foreign,
   instructionIf sea "Determine coverage by location.",instructionIf (sea && inSpaceOrOcean x.site) "Covered activity.",
   us (sea && x.site == .inSpace),us (sea && x.site == .unclaimedWater),us (sea && x.site == .antarctica),
   instructionIf (transit || comms || natural) "Exclude from the space or ocean rule.",
   instructionIf transit "Use the transportation rule.",instructionIf comms "Use the communications rule.",
   instructionIf natural "Natural deposits are sourced under §638.",
   instructionIf natural "Apply only U.S.-recognized foreign jurisdiction.",
   us (a matches .internationalTransmission true _),
   amountIf (ok && (a matches .internationalTransmission false _)) v.foreign,
   us (a matches .internationalTransmission false _),
   instructionIf comms "Cross-border transmission of communications or data involving the United States."]

def madeAbroad (domestic : Nat) : SourceActivity :=
  {income := 120000,expensesAllocated := 20000,kind := .madeInventory ⟨domestic,100⟩,
   regulatoryBasesAndNoOverride := true}
def vesselTrip (alien : Bool) : SourceActivity :=
  {madeAbroad 0 with kind := .transport true false true false true alien,directlyRelatedServices := true}
theorem vessel_service_source :
    netSplitActivity (vesselTrip true) = some ⟨50000,50000⟩ ∧
    netSplitActivity (vesselTrip false) = none ∧
    netSplitActivity (madeAbroad 20) = some ⟨20000,80000⟩ := by
  refine ⟨?_,?_,?_⟩ <;> decide +kernel
end TaxLaw.CorporateEarningsLaw
