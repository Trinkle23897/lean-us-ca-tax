import TaxLaw.CompanyRateOrder
namespace TaxLaw.EnterpriseLaw
open Lean
open Franchise (Industry)
-- The annual calculation harmonizes the principal and the
-- "notwithstanding" provision for each industry. A dissolution
-- charge is a separate question, never added automatically.
inductive Measure where
  | onlyMinimum | prior | bothOneFloor | transitionTwoFloors | thisYear
  deriving Repr,ToJson,DecidableEq
structure Accounting where
  taxYearStarts : Nat
  startsHere : Bool
  endsHere : Bool
  straddles1999ToFirstPost1999Year : Bool
  deriving Repr,ToJson,FromJson
def basis (k : Industry) (x : Accounting) : Measure :=
   if 2000 ≤ x.taxYearStarts then
     if x.straddles1999ToFirstPost1999Year then .transitionTwoFloors else .thisYear
   else if x.startsHere && x.endsHere then .thisYear
   else if k == .operating && x.startsHere then .onlyMinimum
   else if x.endsHere then .bothOneFloor else .prior
def Uses (k : Industry) (a : Accounting) : Measure → Prop
   | .transitionTwoFloors => 2000 ≤ a.taxYearStarts ∧ a.straddles1999ToFirstPost1999Year
   | .thisYear => (2000 ≤ a.taxYearStarts ∧ ¬a.straddles1999ToFirstPost1999Year) ∨
                   (a.taxYearStarts < 2000 ∧ a.startsHere ∧ a.endsHere)
   | .onlyMinimum => a.taxYearStarts < 2000 ∧ k = .operating ∧ a.startsHere ∧ ¬a.endsHere
   | .bothOneFloor => a.taxYearStarts < 2000 ∧ a.endsHere ∧ ¬a.startsHere
   | .prior => a.taxYearStarts < 2000 ∧ ¬a.endsHere ∧ (k ≠ .operating ∨ ¬a.startsHere)
theorem basis_by_year (k : Industry) (x : Accounting) (m : Measure) :
   basis k x = m ↔ Uses k x m := by
  cases m <;> unfold Uses basis <;> grind
structure Bases where
   priorTaxable : Nat
   presentTaxable : Nat
   minimumThen : Nat
   minimumNow : Nat
   deriving Repr,ToJson,FromJson
def onIncome (amount bps : Nat) := (amount*bps+5000)/10000
def annualBill (b : Bases) (bps : Nat) : Measure → Nat
   | .prior => max b.minimumNow (onIncome b.priorTaxable bps)
   | .thisYear => max b.minimumNow (onIncome b.presentTaxable bps)
   | .bothOneFloor => max b.minimumNow (onIncome b.priorTaxable bps+onIncome b.presentTaxable bps)
   | .transitionTwoFloors => max b.minimumThen (onIncome b.priorTaxable bps)+
                             max b.minimumNow (onIncome b.presentTaxable bps)
   | .onlyMinimum => b.minimumNow
theorem corresponds_to_period (p : Franchise.Period) :
  annualBill ⟨p.priorBase,p.currentBase,p.minimumThen,p.minimumNow⟩ p.rateBps
    (basis (Franchise.industry p) ⟨p.begins,p.startsTrade,p.endsTrade,p.inTransition⟩) =
    Franchise.annual p := by
  simp only [basis,annualBill,Franchise.annual,Franchise.rated,onIncome];grind
theorem one_vs_two_minimums (b : Bases) (r : Nat) :
   b.minimumNow ≤ annualBill b r .bothOneFloor ∧
   b.minimumNow+b.minimumThen ≤ annualBill b r .transitionTwoFloors := by
  simp [annualBill];omega
end TaxLaw.EnterpriseLaw
