import TaxLaw.IndexedMinimumRelief
import TaxLaw.ServiceStock
namespace TaxLaw.FinancingLaw
open Lean
open Remuneration
deriving instance Repr,FromJson,ToJson for StateOption
def employeeEffect (x : StateOption) :=
 (qualifies x,qualifies x && !x.elected83b)
def StateGrantTest (x : StateOption) : Prop :=
 x.grant.valid ∧ x.exercised.valid ∧ x.lastDay.valid ∧
 x.designatedAtGrantEmployeeOfIssuer ∧ 1997≤x.grant.year ∧ x.grant.year≤2001 ∧
 x.grant.stamp≤x.exercised.stamp ∧ (x.exercised.stamp≤x.lastDay.stamp ∨
 ISO.within x.lastDay (if x.permanentlyDisabled then 12 else 3) x.exercised) ∧
 x.issuerEarnings≤40000 ∧ x.cumulativeShares≤1000 ∧ x.grantValues<100000
theorem grant_then_election (x : StateOption) (v : Bool × Bool) :
 some (employeeEffect x)=some v ↔
 (v.1 ↔ StateGrantTest x) ∧ (v.2 ↔ v.1 ∧ ¬x.elected83b) := by
 rcases v with ⟨a,b⟩
 simp [employeeEffect,qualifies,StateGrantTest,ExclusionLaw.sameAnswer a,ExclusionLaw.sameAnswer b]; grind
-- A homogeneous tranche in grant order. Use cents at the
-- actual grant date, prior shares include every class.
structure EmployeeLot where
 precedingShares : Nat
 totalGrantValueInCentsSoFar : Nat
 nextCount : Nat
 nextPriceCentsAtGrant : Nat
 deriving Repr,FromJson,ToJson
def grantOrder (x : EmployeeLot) :=
 let c:=min x.nextCount (1000-x.precedingShares)
 if x.totalGrantValueInCentsSoFar≥10000000 then 0
 else if x.nextPriceCentsAtGrant=0 then c
 else min c ((9999999-x.totalGrantValueInCentsSoFar)/x.nextPriceCentsAtGrant)
theorem permitted_through (x : EmployeeLot) (n : Nat) (pos : n>0) :
 n≤grantOrder x ↔ n≤x.nextCount ∧ n+x.precedingShares≤1000 ∧
 n*x.nextPriceCentsAtGrant+x.totalGrantValueInCentsSoFar<10000000 := by
 unfold grantOrder
 by_cases bad:x.totalGrantValueInCentsSoFar≥10000000
 · simp [bad];omega
 by_cases free:x.nextPriceCentsAtGrant=0
 · simp [bad,free];omega
 have h : n≤(9999999-x.totalGrantValueInCentsSoFar)/x.nextPriceCentsAtGrant ↔
    n*x.nextPriceCentsAtGrant≤9999999-x.totalGrantValueInCentsSoFar := Nat.le_div_iff_mul_le (by omega)
 simp [bad,free];omega
theorem maximum_tranche (x : EmployeeLot) (v : Nat) :
 some (grantOrder x)=some v ↔ ∀ n>0, n≤v ↔
 n≤x.nextCount ∧ n+x.precedingShares≤1000 ∧ n*x.nextPriceCentsAtGrant+x.totalGrantValueInCentsSoFar<10000000 := by
 simp only [Option.some.injEq]
 constructor
 · rintro rfl n h;exact permitted_through x n h
 intro h
 have a:=h (v+1) (by omega)
 have b:=h (grantOrder x+1) (by omega)
 have s:=permitted_through x (v+1) (by omega)
 have t:=permitted_through x (grantOrder x+1) (by omega)
 omega
structure OptionP where
 grant : StateOption
 exerciseCost : Nat
 spreadRecognizedAbsent421 : Nat
 sameYearAsInclusion : Bool
 qualifiesForRecognizedLoss422c2 : Bool
 realized : Nat
 deriving Repr,FromJson,ToJson
def exerciseMinimum (x : OptionP) :=
 if !(qualifies x.grant) then none else
 let a:=if x.sameYearAsInclusion && x.qualifiesForRecognizedLoss422c2 then
    min x.spreadRecognizedAbsent421 (x.realized-x.exerciseCost) else x.spreadRecognizedAbsent421
 some (a,a+x.exerciseCost)
theorem state_stock_basis (x : OptionP) (v : Nat × Nat) :
 exerciseMinimum x=some v ↔ StateGrantTest x.grant ∧ v.2=x.exerciseCost+v.1 ∧
 if x.sameYearAsInclusion ∧ x.qualifiesForRecognizedLoss422c2 ∧ x.realized<x.exerciseCost+x.spreadRecognizedAbsent421
 then v.1=x.realized-x.exerciseCost else v.1=x.spreadRecognizedAbsent421 := by
 rcases v with ⟨a,b⟩
 have h:=((grant_then_election x.grant (employeeEffect x.grant)).mp rfl).1
 simp only [employeeEffect] at h
 simp [exerciseMinimum];grind
def earlyOption (same : Bool) : OptionP :=
 ⟨⟨true,⟨2001,12,31⟩,⟨2003,1,5⟩,⟨2003,2,4⟩,false,40000,1000,99999,false⟩,60000,80000,same,true,90000⟩
end TaxLaw.FinancingLaw
