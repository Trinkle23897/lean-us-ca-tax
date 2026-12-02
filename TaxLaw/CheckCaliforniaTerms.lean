import TaxLaw.StatutoryCheck
import TaxLaw.TiesToEarlierLaw

namespace TaxLaw.CheckCaliforniaTerms
open Lean StatutoryCheck ConstructionLaw

/-- RTC §17017 concerns geographical uses in the Personal Income Tax Law.
    A negative answer means that the place was not expressly included. -/
inductive Usage where
  | otherSense
  | geographic (place : Conform.Place)
  deriving Repr, ToJson, FromJson

def included : Usage → Outcome Bool
  | .otherSense => .outside
  | .geographic p => .ordinary (Conform.geographical p)

def namedPlace (x : Usage) (y : Outcome Bool) : Prop :=
  match x with
  | .otherSense => y = .outside
  | .geographic p => y = .ordinary (decide (p = .state ∨ p = .dc ∨ p = .possession))

theorem places (x : Usage) (y : Outcome Bool) : included x = y ↔ namedPlace x y := by
  cases x with
  | otherSense => exact eq_comm
  | geographic p => cases p <;> exact eq_comm

def unitedStates := rule namedPlace included places (.geographic .possession)

/-- Test one act, right, civil suit, civil proceeding, or liability under
    the repealed provision. For a right, use the start of accrual. For a
    liability, use when it arose, even if enforcement came later. -/
inductive Protection where
  | unaffected
  | enforceRightAsBefore
  | enforceLiabilityAsBefore
  | noPriorItemShown
  deriving Repr, DecidableEq, ToJson

def protectedItem : Conform.PriorItem → Protection
  | .act | .civilSuit | .civilProceeding => .unaffected
  | .right => .enforceRightAsBefore
  | .liability => .enforceLiabilityAsBefore

def datesQuestion := "Identify the legally effective repeal date and the date of this item"
def orderQuestion := "Determine whether the item preceded the repeal on the same day"

def savings (x : Repeal) : Outcome Protection :=
  if !x.arose.valid || !x.repealed.valid then .needs datesQuestion
  else if x.arose.stamp == x.repealed.stamp && x.occurredFirstSameDay.isNone then
    .needs orderQuestion
  else if antedates x then .ordinary (protectedItem x.item)
  else .ordinary .noPriorItemShown

def continues (x : Repeal) (y : Outcome Protection) : Prop :=
  if x.arose.valid ∧ x.repealed.valid then
    if x.arose.stamp < x.repealed.stamp then y = .ordinary (protectedItem x.item)
    else if x.repealed.stamp < x.arose.stamp then y = .ordinary .noPriorItemShown
    else match x.occurredFirstSameDay with
      | none => y = .needs orderQuestion
      | some true => y = .ordinary (protectedItem x.item)
      | some false => y = .ordinary .noPriorItemShown
  else y = .needs datesQuestion

theorem enforce (x : Repeal) (y : Outcome Protection) : savings x = y ↔ continues x y := by
  unfold savings continues antedates
  cases x.occurredFirstSameDay with
  | none => simp; grind
  | some b => cases b <;> simp <;> grind

def preserve := rule continues savings enforce
  { item := .liability, arose := ⟨2024,12,31⟩, repealed := ⟨2025,1,1⟩, occurredFirstSameDay := none }

/-- RTC §17038 selects the series by the start of the referenced tax year.
    A separate provision can supply a different index. -/
structure IndexYear where
  beginsIn : Nat
  otherIndexGoverns : Bool
  deriving Repr, ToJson, FromJson

def indexFor (x : IndexYear) : Outcome Series :=
  match annualIndex (x.beginsIn, x.otherIndexGoverns) with
  | none => .outside
  | some index => .ordinary index

def selected (x : IndexYear) (y : Outcome Series) : Prop :=
  if x.otherIndexGoverns then y = .outside
  else (x.beginsIn < 1984 ∧ y = .ordinary .allUrbanOriginal) ∨
    (1984 ≤ x.beginsIn ∧ y = .ordinary .allUrbanRentalEquivalent)

theorem prices (x : IndexYear) (y : Outcome Series) : indexFor x = y ↔ selected x y := by
  unfold selected indexFor annualIndex
  grind

def series := rule selected indexFor prices ⟨2025, false⟩

end TaxLaw.CheckCaliforniaTerms
