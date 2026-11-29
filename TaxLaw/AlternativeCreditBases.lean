import TaxLaw.TaxOnTwoCompanyBases
import TaxLaw.CalendarOfConformity
namespace TaxLaw.MinimumLaw
open Lean
open California (Date)
open California.Construction (specifiedDate)

structure Preference where
  corporate : Bool
  sectionNumber : Nat
  subsection : String
  paragraph : Nat
  deriving Repr, ToJson, FromJson

inductive CreditBase where
  | inHypothetical | outsideHypothetical | noHypothetical
  deriving DecidableEq, Repr, ToJson

def onlyExclusions (x : Preference) : CreditBase :=
  if x.corporate then .noHypothetical
  else if Minimum.exclusion x.sectionNumber x.subsection x.paragraph then .inHypothetical
  else .outsideHypothetical

theorem hypothetical_items (x : Preference) (v : CreditBase) :
    some (onlyExclusions x) = some v ↔
    (v = .noHypothetical ↔ x.corporate) ∧
    (v = .inHypothetical ↔ ¬x.corporate ∧
     (x.sectionNumber,x.subsection,x.paragraph) ∈ [(56,"b",1),(57,"a",1),(57,"a",5),(57,"a",7)]) := by
  cases v <;> simp [onlyExclusions,Minimum.exclusion] <;> grind

/-- §17501(a)-(b). The reference date concerns Subchapter D.
    Part VI for state AMT has its separate date in §17062.1. -/
inductive DeferredPart where
  | pensionI | optionsII | fundingIII
  deriving Repr, DecidableEq, ToJson, FromJson
inductive Adoption where
  | followsFederal | cutOff (day : Date) | specificException
  deriving Repr, DecidableEq, ToJson
structure SubjectYear where
  part : DeferredPart
  yearBegan : Nat
  specificChange : Option Bool
  deriving Repr, ToJson, FromJson

def adopted (p : SubjectYear) : Option Adoption :=
  if p.yearBegan != 2024 && p.yearBegan != 2025 then none else
  match p.specificChange with
  | none => none
  | some true => some .specificException
  | some false =>
    if p.part == .optionsII then (specifiedDate p.yearBegan).map Adoption.cutOff else some .followsFederal

def ControllingDate (p : SubjectYear) (v : Adoption) :=
  p.yearBegan ∈ [2024,2025] ∧
  ((p.specificChange = some true ∧ v = .specificException) ∨
   (p.specificChange = some false ∧
    (if p.part = .optionsII then v = .cutOff ⟨if p.yearBegan = 2024 then 2015 else 2025,1,1⟩
     else v = .followsFederal)))

theorem separate_part_ii (p : SubjectYear) (v : Adoption) :
    adopted p = some v ↔ ControllingDate p v := by
  have old : specifiedDate 2024 = some ⟨2015,1,1⟩ := by decide +kernel
  have newYear : specifiedDate 2025 = some ⟨2025,1,1⟩ := by decide +kernel
  simp only [adopted, ControllingDate]
  cases p.specificChange <;> simp <;> grind

def planAt (y : Nat) : SubjectYear := ⟨.optionsII,y,some false⟩

/-- Exact quarter-dollar exemption before rounding the reduction
    to whole dollars on Schedule P (100). -/
def priorExemption (a : Int) := max 0 (160000 - max 0 (a - 150000))
theorem exemption_three_ranges (a : Int) (v : Int) :
    some (priorExemption a) = some v ↔
    (a ≤ 150000 ∧ v=160000) ∨
    (150000 < a ∧ a < 310000 ∧ v+a = 310000) ∨
    (310000 ≤ a ∧ v=0) := by simp [priorExemption]; omega

theorem schedule_p_uses_old_exemption (a taxable : Int) (financial : Bool) :
    California.Enterprise.companyTMT financial taxable a =
      California.portion (max 0 (a - (priorExemption a + 1) / 4)) 665 +
      if financial then California.percent taxable 2 else 0 := by
  have e : California.pos (40000 - California.percent (California.pos (a-150000)) 25) =
      (priorExemption a+1)/4 := by
    simp only [California.pos, California.percent, California.nearest, priorExemption]
    omega
  unfold California.Enterprise.companyTMT
  rw [e]
  rfl
end TaxLaw.MinimumLaw
