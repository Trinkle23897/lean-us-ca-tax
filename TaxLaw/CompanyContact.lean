import TaxLaw.FinancialCompany
import TaxLaw.Deductible
import TaxLaw.StateLiability
namespace TaxLaw.CorpContact
open Lean
open California Enterprise

-- Carry forward the enacted 2011 figures until the first DIR change
-- applicable to this paragraph. The supplied prior values must be
-- for the immediately preceding year.
def limits (year sales assets wages : Nat) (change : Int) :=
  if year < 2011 then none else
  if year = 2011 then some (500000,50000,50000) else
    some (Definitions.indexCA sales change,Definitions.indexCA assets change,Definitions.indexCA wages change)

theorem franchise_index (s p w y : Nat) (delta : Int) :
    (limits y s p w delta = none ↔ y < 2011) ∧
    limits 2011 s p w delta = some (500000,50000,50000) ∧
    (2012 ≤ y → limits y s p w delta = some
      (Definitions.indexCA s delta,Definitions.indexCA p delta,Definitions.indexCA w delta)) := by
  unfold limits; grind

theorem current_limits :
    limits 2025 735019 73502 73502 300 = some (757070,75707,75707) := by decide +kernel

def passes (f : Factor) (amount : Nat) : Prop :=
  amount < f.here ∨ f.total < 4*f.here

def valid (a : Corp.Activities) : Prop :=
  a.sales.here ≤ a.sales.total ∧ a.property.here ≤ a.property.total ∧ a.payroll.here ≤ a.payroll.total

def grounds (a : Corp.Activities) : Prop :=
  a.activeForProfit ∨ a.incorporatedHere ∨ a.commerciallyDomiciledHere ∨
  passes a.sales 757070 ∨ passes a.property 75707 ∨ passes a.payroll 75707

theorem doing_iff (a : Corp.Activities) :
    (Corp.nexus a = none ↔ ¬ valid a) ∧
    (Corp.nexus a = some true ↔ valid a ∧ grounds a) ∧
    (Corp.nexus a = some false ↔ valid a ∧ ¬grounds a) := by
  simp [Corp.nexus,doingBusiness,Factor.exceeds,grounds,passes,valid,or_assoc]
  grind

theorem aggregate_valid (f : Factor) (parts : List Factor)
    (h : f.here ≤ f.total) (hs : ∀ t ∈ parts, t.here ≤ t.total) :
    (Franchise.factor f parts).here ≤ (Franchise.factor f parts).total := by
  apply Nat.add_le_add h
  induction parts with
  | nil => simp
  | cons t rest ih =>
    simp only [List.map_cons,List.sum_cons]
    exact Nat.add_le_add (hs _ (by simp)) (ih (fun u hu => hs _ (by simp [hu])))

def full (a : Corp.Activities) (v : Franchise.Additional) : Corp.Activities :=
  {a with sales := Franchise.factor a.sales v.sales,
          property := Franchise.factor a.property v.property,
          payroll := Franchise.factor a.payroll v.payroll}

def ordered (a : Corp.Activities) (v : Franchise.Additional) :=
  a.sales :: a.property :: a.payroll :: v.sales ++ v.property ++ v.payroll

theorem distributive (a : Corp.Activities) (v : Franchise.Additional) :
    Franchise.nexus a v = some true ↔
      (∀ t ∈ ordered a v, t.here ≤ t.total) ∧ grounds (full a v) := by
  change (if (ordered a v).any (fun t => t.here > t.total) then none else
    Corp.nexus (full a v)) = some true ↔ _
  by_cases ok : ∀ t ∈ ordered a v, t.here ≤ t.total
  · have hh : valid (full a v) := by
      refine ⟨?_,?_,?_⟩ <;> apply aggregate_valid
      all_goals first | exact ok _ (by simp [ordered]) | exact fun t h => ok _ (by simp [ordered,h])
    have clear : (ordered a v).any (fun t => t.here > t.total) = false := by
      simpa using ok
    simp [clear,(doing_iff _).2.1,hh]
    exact fun _ => ok
  · simp [ok]

theorem rejects_offset (a : Corp.Activities) (v : Franchise.Additional) (t : Factor)
    (m : t ∈ ordered a v) (bad : t.here > t.total) : Franchise.nexus a v = none := by
  have h : (ordered a v).any (fun t => t.here > t.total) := by simp; exact ⟨t,m,bad⟩
  unfold ordered at h
  simp only [Franchise.nexus,h,↓reduceIte]
end TaxLaw.CorpContact
