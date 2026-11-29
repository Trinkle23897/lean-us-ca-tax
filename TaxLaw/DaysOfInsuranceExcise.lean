import TaxLaw.DelaysAndDenials
namespace TaxLaw.DefinitionLaw
open Lean
open California (Date)
/-- Receipt and claims evidence is prepared for one liable person.
    Multiple simultaneous failures of the same contract and insured
    count once on that day. Labels are synthetic, stable identifiers. -/
abbrev IncidentDay := Nat × Nat × Date
structure CareTax where
  failuresOfCOrDForQualifiedContracts : List IncidentDay
  personsContractsAndDaysEstablished : Bool
  reasonableCauseAndNotWillful : Bool
  wouldBeExcessive : Nat
  amountActuallyWaivedBySecretary : Nat
  deriving Repr,ToJson,FromJson
def totalExcise (x : CareTax) :=
  100*x.failuresOfCOrDForQualifiedContracts.eraseDups.length
def assessed (x : CareTax) : Option Nat :=
 if !x.personsContractsAndDaysEstablished || !x.failuresOfCOrDForQualifiedContracts.all (·.2.2.valid)
   || x.amountActuallyWaivedBySecretary > min (totalExcise x) (if x.reasonableCauseAndNotWillful then x.wouldBeExcessive else 0)
 then none else some (totalExcise x-x.amountActuallyWaivedBySecretary)
theorem discretionary_reduction (x : CareTax) (v : Nat) :
 assessed x=some v ↔ x.personsContractsAndDaysEstablished ∧
 (∀ k∈x.failuresOfCOrDForQualifiedContracts,k.2.2.valid) ∧
 (x.amountActuallyWaivedBySecretary≠0 →
    x.reasonableCauseAndNotWillful ∧ x.amountActuallyWaivedBySecretary≤x.wouldBeExcessive) ∧
 v+x.amountActuallyWaivedBySecretary=100*x.failuresOfCOrDForQualifiedContracts.eraseDups.length := by
 rw [← List.all_eq_true]
 unfold assessed totalExcise
 grind
def deniedTwice : CareTax :=
 let d : Date:=⟨2025,4,1⟩
 ⟨[(1,1,d),(1,1,d),(1,2,d),(2,2,d)],true,true,125,100⟩
end TaxLaw.DefinitionLaw
