import TaxLaw.StatutoryCheck
import TaxLaw.BusinessDays

namespace TaxLaw.CheckLastDay
open Lean StatutoryCheck California

inductive Location where
  | federalOfficeOutsideDCWithinDistrict | districtOfColumbia | outsideDistrict | other
  deriving Repr, DecidableEq, FromJson, ToJson

structure Calendar where
  requiredPlace : Location
  dcHolidays : List Date
  statewideOfficeHolidays : List Date
  deriving Repr, FromJson, ToJson

def closures (c : Calendar) :=
  if c.requiredPlace = .federalOfficeOutsideDCWithinDistrict then
    c.dcHolidays ++ c.statewideOfficeHolidays
  else c.dcHolidays

def Working (c : Calendar) (d : Date) : Prop :=
  d.valid ∧ civilDay d % 7 < 5 ∧ d ∉ c.dcHolidays ∧
    (c.requiredPlace = .federalOfficeOutsideDCWithinDistrict → d ∉ c.statewideOfficeHolidays)

theorem open_iff (c : Calendar) (d : Date) :
    Secured.openDay (closures c) d ↔ Working c d := by
  by_cases h : c.requiredPlace = .federalOfficeOutsideDCWithinDistrict <;>
    simp [Secured.openDay,closures,Working,h,and_assoc]

def First (c : Calendar) (start selected : Date) : Prop :=
  start.valid ∧ Working c selected ∧ ∃ pre post,
    (List.range 32).map (fun n => Statute.plusDays n start) = pre ++ selected :: post ∧
    ∀ d ∈ pre, ¬Working c d

theorem first_iff (c : Calendar) (start selected : Date) :
    Returns.following start (closures c) = some selected ↔ First c start selected := by
  unfold First Returns.following
  by_cases h : start.valid
  · simp only [h, Bool.not_true, Bool.false_eq_true, ite_false, true_and, List.find?_eq_some_iff_append]
    simp [← open_iff]
  · simp [h]

structure Act where
  internalRevenueDeadline : Bool
  lastDay : Date
  authorizedExtensionTo : Option Date
  calendar : Calendar
  performedOn : Date
  deriving Repr, FromJson, ToJson

def authorized (x : Act) := x.authorizedExtensionTo.getD x.lastDay
def datesOK (x : Act) :=
  x.lastDay.valid && x.performedOn.valid && (authorized x).valid &&
    (authorized x).stamp ≥ x.lastDay.stamp && (closures x.calendar).all Date.valid

structure Effect where
  lastTimely : Date
  withinTime : Bool
  deriving DecidableEq, Repr, ToJson

private def invalid : Outcome Effect := .needs "Check the date, extension and holiday dates."
private def more : Outcome Effect := .needs "Supply a longer working-day calendar."

def run (x : Act) : Outcome Effect :=
  if !x.internalRevenueDeadline then .outside
  else if !datesOK x then invalid
  else match Returns.following (authorized x) (closures x.calendar) with
    | none => more
    | some d =>
      let result := Effect.mk d (x.performedOn.stamp ≤ d.stamp)
      if d = authorized x then .ordinary result else .special result

def Law (x : Act) (y : Outcome Effect) : Prop :=
  (¬x.internalRevenueDeadline ∧ y = .outside) ∨
  (x.internalRevenueDeadline ∧
    ((¬datesOK x ∧ y = invalid) ∨ (datesOK x ∧
      (((¬ ∃ d, First x.calendar (authorized x) d) ∧ y = more) ∨
      ∃ d, First x.calendar (authorized x) d ∧
        let result := Effect.mk d (x.performedOn.stamp ≤ d.stamp)
        ((d = authorized x ∧ y = .ordinary result) ∨ (d ≠ authorized x ∧ y = .special result))))))

theorem timely (x : Act) (y : Outcome Effect) : run x = y ↔ Law x y := by
  cases k : Returns.following (authorized x) (closures x.calendar) <;>
    simp [Law, run, ← first_iff, k] <;> grind

def deadline : Rule :=
  rule Law run timely ⟨true,⟨2026,1,31⟩,none,⟨.other,[],[]⟩,⟨2026,2,2⟩⟩

end TaxLaw.CheckLastDay
