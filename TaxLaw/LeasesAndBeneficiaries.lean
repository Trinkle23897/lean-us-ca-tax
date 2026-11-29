import TaxLaw.ClassesFromFederalDefinitions
namespace TaxLaw.ExpenseLaw
open Lean
open Machine (Owner Allocation Work)
deriving instance Repr, ToJson, FromJson for Owner, Allocation, Work

def allowedHolder (ca : Bool) : Owner → Bool
 | .direct => !ca
 | .lifeTenantRemainder => true
 | .trust instrument byIncome => instrument.getD byIncome≤10000
 | .estate byIncome => !ca && byIncome≤10000

/-- CA here asks solely about §24354's allocation, i.e.
    the two capacities mentioned in that section. -/
def apportioned (ca : Bool) (x : Allocation) :=
 if x.usedInBusinessOrHeldToProduceIncome && x.allowance≤x.totalAdjustedBasis &&
      allowedHolder ca x.owner then some (Machine.share x) else none

def OwnerShares (ca : Bool) (x : Allocation) (v : Nat × Nat) :=
 x.usedInBusinessOrHeldToProduceIncome ∧ x.allowance≤x.totalAdjustedBasis ∧
   v.1+v.2=x.allowance ∧ match x.owner with
     | .direct => ¬ca ∧ v.2=0
     | .lifeTenantRemainder => v.2=0
     | .trust instrument byIncome =>
         let pct := instrument.getD byIncome
         pct≤10000 ∧ v.2=min x.allowance ((x.allowance*pct+5000)/10000)
     | .estate pct => ¬ca ∧ pct≤10000 ∧ v.2=min x.allowance ((x.allowance*pct+5000)/10000)

theorem instrument_before_income (ca : Bool) (x : Allocation) (v : Nat × Nat) :
    apportioned ca x=some v ↔ OwnerShares ca x v := by
  obtain ⟨a,b⟩ := v
  cases h : x.owner <;> simp [apportioned,allowedHolder,OwnerShares,Machine.share,Machine.toOthers,h] <;> grind

def trusteeShare (instrument : Option Nat) : Allocation :=
   ⟨.trust instrument 8000,true,80000,20000⟩

/-- Adjusted gain basis per §1011 or RTC §24911. The
    second component records zero assigned to an attached lease. -/
def purchasedBasis (q : Nat × Bool) := (q.1,if q.2 then some 0 else none)

theorem lease_keeps_basis (x : Nat × Bool) (v : Nat × Option Nat) :
   some (purchasedBasis x)=some v ↔
       v.1=x.1 ∧ (x.2 → v.2=some 0) ∧ (¬x.2 → v.2=none) := by
  obtain ⟨t,e⟩ := v
  simp [purchasedBasis];grind

/-- §24350 restricts the portion eligible for the methods in
    §24349(b)(2)-(4). An amount of zero here leaves other methods open. -/
def specialPart (x : Work) :=
  if x.portionBuiltAfter1958>x.basis then none else some (Machine.acceleratedPart x)

theorem three_year_requirement (x : Work) (v : Nat) :
  specialPart x=some v ↔ x.portionBuiltAfter1958≤x.basis ∧
    (¬x.depreciableTangible ∨ x.years<3 → v=0) ∧
    (x.depreciableTangible ∧ x.years≥3 →
      (x.purchasedOriginalUseAndAcquisitionAfter1958 → v=x.basis) ∧
      (¬x.purchasedOriginalUseAndAcquisitionAfter1958 →
        v=if x.constructionCompletedAfter1958 then x.portionBuiltAfter1958 else 0)) := by
  simp [specialPart,Machine.acceleratedPart];grind

def rebuilding (years : Nat) : Work := ⟨true,years,true,35000,false,80000⟩
end TaxLaw.ExpenseLaw
