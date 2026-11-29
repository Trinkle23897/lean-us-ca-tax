import TaxLaw.TwoHeadTests
namespace TaxLaw.ParentLaw
open Lean
open TaxCode.Individual
open PersonalCredit (Id6109 FormerHead)
deriving instance Repr,ToJson,FromJson for Id6109, FormerHead
-- personalUnits counts allowed personal, blind and 65+ exemptions.
-- Dependents in the list meet the other tests independently of ID.
structure Exemptions where
  status : Filing
  federalAGI : Int
  personalUnits : Nat
  dependents : List Id6109
  deriving Repr, ToJson, FromJson
def phase (x : Exemptions) := PersonalCredit.creditLoss x.status x.federalAGI
def steps (x : Exemptions) := (phase x)/6
def permittedUnits (x : Exemptions) := (x.dependents.filter PersonalCredit.usable).length
def applyUnits (x : Exemptions) (lose : Int) :=
  max 0 (153-lose)*x.personalUnits + max 0 (475-lose)*permittedUnits x
def exemption (x : Exemptions) := applyUnits x (phase x)

theorem exact_steps (x : Exemptions) (n : Int) :
   some (steps x) = some n ↔
   let d := x.federalAGI - California.threshold x.status
   let width := if x.status = .mfs then 1250 else 2500
   (n = 0 ∧ d ≤ 0) ∨ (n > 0 ∧ (n-1)*width < d ∧ d ≤ n*width) := by
  simp [steps,phase,PersonalCredit.creditLoss,California.pos];split <;> omega
theorem reduced_units (x : Exemptions) (amount : Int) :
   some (exemption x) = some amount ↔
     amount = x.personalUnits*max 0 (153-6*steps x) + permittedUnits x*max 0 (475-6*steps x) := by
  have l : phase x = 6*steps x := by dsimp only [steps,phase,PersonalCredit.creditLoss];omega
  simp only [exemption,applyUnits,l,Option.some.injEq,Int.mul_comm]
  grind

def exemptFor (c : Calendar) (b : Bool) (agi : Nat) : Exemptions :=
  ⟨fileAs c b,agi,1,if claims c b then [.correct] else []⟩
theorem exemption_for_family (c : Calendar) (b : Bool) (agi : Nat) (h : agi ≤ 100000) :
    exemption (exemptFor c b agi) = if claims c b then 628 else 153 := by
  have t : (agi:Int) ≤ California.threshold (fileAs c b) := by
    cases fileAs c b <;> simp [California.threshold] <;> omega
  have no : steps (exemptFor c b agi) = 0 :=
    Option.some.inj ((exact_steps _ _).mpr (.inl ⟨rfl,by dsimp only [exemptFor];omega⟩))
  apply Option.some.inj
  apply (reduced_units _ _).mpr
  rw [no]
  unfold permittedUnits exemptFor
  cases claims c b <;> simp <;> decide +kernel

def qualifyFormer (x : FormerHead) : Prop :=
  (x.headYearForSamePerson = 2023 ∨ x.headYearForSamePerson = 2024) ∧
  (x.deathYear = 2023 ∨ x.deathYear = 2024) ∧ x.age ≥ 65 ∧ x.adjusted ≤ 98652
def formerAmount (x : FormerHead) :=
  California.seniorHead x.age x.adjusted x.taxable
    (PersonalCredit.recent x.headYearForSamePerson && PersonalCredit.recent x.deathYear)
theorem same_person_required (x : FormerHead) (z : Int) :
   some (formerAmount x) = some z ↔
      (qualifyFormer x ∧ z = min 1860 (California.percent x.taxable 2)) ∨
      (¬qualifyFormer x ∧ z = 0) := by
  simp only [formerAmount,PersonalCredit.recent,California.seniorHead,qualifyFormer]
  grind
end TaxLaw.ParentLaw
