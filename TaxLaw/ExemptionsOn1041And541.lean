import TaxLaw.ExemptionForDisabilityTrust
namespace TaxLaw.FiduciaryLaw
open Lean
open TrustIncome (Kind)
def creditForAGI (x : Int) := (California.Fiduciary.disabilityCredit x).toNat

structure ExemptionFacts where
  entity : Kind
  federalAGI67e : Int
  taxBeforeCredit : Nat
  charges17560de : Nat
  finalDistribution : Bool
  deriving Repr, ToJson, FromJson

structure Reductions where
  federalIncomeDeduction : Nat
  stateIncomeDeduction : Nat
  stateCreditLimit : Nat
  stateAllowed : Nat
  deriving Repr, DecidableEq, ToJson, FromJson

def reductionsOnBoth (x : ExemptionFacts) : Option Reductions :=
  if x.charges17560de>x.taxBeforeCredit then none else
    let cap := TrustIncome.credit x.entity x.federalAGI67e x.finalDistribution
    some ⟨TrustIncome.individualDeduction x.entity,0,cap,min cap (x.taxBeforeCredit-x.charges17560de)⟩

def FederalAllowance (x : Kind) (d : Nat) :=
  match x with
  | .trust _ true => d=5100
  | .trust true false => d=300
  | .trust false false => d=100
  | .estate => d=600
  | .esbtS | .owned | .exempt => d=0

def ReplacingBothAllowances (x : ExemptionFacts) (n : Nat) :=
  if x.finalDistribution then n=0 else
    match x.entity with
    | .estate => n=10
    | .trust _ true => DisabilityBand x.federalAGI67e n
    | .trust _ false => n=1
    | .esbtS | .owned | .exempt => n=0

theorem amount_before_credit_limit (x : ExemptionFacts) (n : Nat) :
    TrustIncome.credit x.entity x.federalAGI67e x.finalDistribution=n ↔ ReplacingBothAllowances x n := by
  cases f:x.finalDistribution
  · cases k:x.entity <;> simp [TrustIncome.credit,ReplacingBothAllowances,f,k,eq_comm]
    next d r =>
      cases r <;> simp [←disability_phaseout,eq_comm]
  · simp [TrustIncome.credit,ReplacingBothAllowances,f,eq_comm]

theorem state_replaces_deduction (x : ExemptionFacts) (v : Reductions) :
    reductionsOnBoth x = some v ↔
       FederalAllowance x.entity v.federalIncomeDeduction ∧ v.stateIncomeDeduction=0 ∧
       ReplacingBothAllowances x v.stateCreditLimit ∧
       v.stateAllowed+ x.charges17560de ≤ x.taxBeforeCredit ∧ v.stateAllowed≤v.stateCreditLimit ∧
       (v.stateAllowed+x.charges17560de=x.taxBeforeCredit ∨ v.stateAllowed=v.stateCreditLimit) := by
  have p (k : Kind) (n : Nat) : TrustIncome.individualDeduction k=n ↔ FederalAllowance k n := by
    cases k <;> simp [TrustIncome.individualDeduction,FederalAllowance,eq_comm]
    next a b => cases a <;> cases b <;> simp
  cases v
  simp [reductionsOnBoth,←p,←amount_before_credit_limit]
  grind

def taxOfTrust (agi : Int) : ExemptionFacts := ⟨.trust false true,agi,21000,1200,false⟩
end TaxLaw.FiduciaryLaw
