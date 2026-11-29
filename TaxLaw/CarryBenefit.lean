import TaxLaw.SnapshotForCorporations
import TaxLaw.TaxDeduction
import TaxLaw.FamilyBenefits
namespace TaxLaw.ProtectedLaw
open Lean
open SALT
deriving instance Repr,ToJson,FromJson for SALT.Benefit
deriving instance Repr,ToJson,FromJson for CreditAdjustment
deriving instance Repr,ToJson,FromJson for RecoveredItem
deriving instance Repr,ToJson for SALT.Treatment
-- §111(c) tests expiration at the start of the year of
-- recovery. Amounts are portions of the recovered item,
-- not the prior tax savings measured in dollars.
structure MatchedBenefit where
  yearOfRecovery : Nat
  recoveredDeductedOrAllowableCredit : Nat
  previouslyReducedTax : Nat
  distinctCarryPortion : Nat
  lastEligibleYear : Option Nat
  deriving Repr,ToJson,FromJson
def toBenefit (x : MatchedBenefit) : SALT.Benefit :=
 ⟨x.recoveredDeductedOrAllowableCredit,x.previouslyReducedTax,
   if x.lastEligibleYear.all (·≥x.yearOfRecovery) then x.distinctCarryPortion else 0⟩
def reduction (x : MatchedBenefit) : Option Nat :=
 if x.previouslyReducedTax+x.distinctCarryPortion>x.recoveredDeductedOrAllowableCredit then none else
 some (benefited (toBenefit x))
theorem before_this_year (x : MatchedBenefit) (v : Nat) :
 reduction x=some v ↔
 x.previouslyReducedTax+x.distinctCarryPortion≤x.recoveredDeductedOrAllowableCredit ∧
 (if ∃ y, x.lastEligibleYear=some y ∧ y<x.yearOfRecovery then v=x.previouslyReducedTax
  else v=x.previouslyReducedTax+x.distinctCarryPortion) := by
 cases h:x.lastEligibleYear <;> simp [reduction,toBenefit,benefited,h] <;> grind
def taxIncrease (k : CreditAdjustment) := increase k
theorem exceptions_to_increase (k : CreditAdjustment) (v : Nat) :
 some (taxIncrease k)=some v ↔ match k with
 | .other down b => if down then v=min (b.actualReductionPortion+b.separateUnexpiredCarryPortion) b.amount else v=0
 | .credit46 | .foreign => v=0 := by
 cases k with
 | other d b => cases d <;> simp [taxIncrease,increase,benefited,Nat.min_comm] <;> grind
 | credit46 | foreign => simp [taxIncrease,increase];grind

def unbenefited (t : SALT.Benefit) := t.amount-t.actualReductionPortion-t.separateUnexpiredCarryPortion
theorem either_effect (p : RecoveredItem) (v : SALT.Treatment) :
 some (consequences p)=some v ↔ match p with
 | .adjustment c => v=.increaseTax (increase c)
 | .deduction d => v=.excluded (unbenefited d)
 | .retained n specialOnly => v=.excluded (n+unbenefited specialOnly) := by
 have e (t : SALT.Benefit) : t.amount-benefited t=unbenefited t := by unfold unbenefited benefited;omega
 cases p <;> simp [consequences,e] <;> grind
def noSmogInterest (x : Bool × Nat) := if x.1 then 0 else x.2
theorem fee_not_deductible (x : Bool × Nat) (v : Nat) :
 some (noSmogInterest x)=some v ↔ (x.1 → v=0) ∧ (¬x.1 → v=x.2) := by
 simp [noSmogInterest];grind
def carryEnd (y : Nat) : MatchedBenefit := ⟨2025,6000,1800,1000,some y⟩
end TaxLaw.ProtectedLaw
