import TaxLaw.CapitalizingCirculation
namespace TaxLaw.MinimumLaw
open Lean
/-- 26 CFR 1.193-1. Evaluate the entire mixture used at ONE
    time. All market values use prices at the time of injection. -/
inductive Method193 where
  | june1979 (paragraph : Nat)
  | taxpayerApproval4993 | regulation4993 | taxpayerApproval193 | other
  deriving DecidableEq,Repr,ToJson,FromJson

def qualifies193 : Method193 → Bool
  | .june1979 n => 1 ≤ n && n ≤ 9
  | .other => false
  | _ => true

structure Injection where
  method : Method193
  injectionYear : Nat
  paymentOrAccrualYear : Nat
  totalCost : Nat
  costOfHydrocarbon : Nat
  valueIfSeparatedBeforeUse : Nat
  demonstratedRecoveryValue : Option Nat
  elected263c : Bool
  otherwiseDeductibleInChapter1 : Bool
  amountsForOneInjectionAndTimingVerified : Bool
  deriving Repr,ToJson,FromJson

def valueOfRecovery (x : Injection) :=
  x.demonstratedRecoveryValue.getD x.valueIfSeparatedBeforeUse
def allowedHere (x : Injection) :=
  qualifies193 x.method && !x.elected263c && !x.otherwiseDeductibleInChapter1
def availableFacts (x : Injection) :=
  x.amountsForOneInjectionAndTimingVerified && x.costOfHydrocarbon ≤ x.totalCost

structure Recovered where
  year : Nat
  value : Nat
  significant : Bool
  excluded : Nat
  section193 : Nat
  deriving Repr,ToJson,DecidableEq

def injected (x : Injection) : Option Recovered :=
  if !availableFacts x then none else
    let value := valueOfRecovery x
    let significant := 4*value ≥ x.totalCost && value > 0
    let excluded := if significant then min value x.costOfHydrocarbon else 0
    some ⟨max x.injectionYear x.paymentOrAccrualYear, value, significant, excluded,
          if allowedHere x then x.totalCost-excluded else 0⟩

def InjectantRule (x : Injection) (v : Recovered) :=
  availableFacts x ∧ v.year = max x.injectionYear x.paymentOrAccrualYear ∧
  v.value = valueOfRecovery x ∧
  (v.significant ↔ v.value > 0 ∧ x.totalCost ≤ 4*v.value) ∧
  v.excluded = (if v.significant then min v.value x.costOfHydrocarbon else 0) ∧
  (if qualifies193 x.method ∧ ¬x.elected263c ∧ ¬x.otherwiseDeductibleInChapter1
   then v.excluded+v.section193=x.totalCost else v.section193=0)

theorem later_year_and_value (x : Injection) (v : Recovered) :
    injected x = some v ↔ InjectantRule x v := by
  have bound : availableFacts x → x.costOfHydrocarbon ≤ x.totalCost := by simp [availableFacts]
  cases v
  simp [injected,InjectantRule,allowedHere]
  grind

def valueShown (d : Option Nat) : Injection :=
  ⟨.taxpayerApproval193,1981,1980,100,80,80,d,false,false,true⟩

theorem four_hydrocarbon_examples :
    let amount := fun x => (injected x).map Recovered.section193
    amount (valueShown none) = some 20 ∧ amount (valueShown (some 24)) = some 100 ∧
    amount (valueShown (some 40)) = some 60 ∧
    amount {(valueShown none) with costOfHydrocarbon := 24, valueIfSeparatedBeforeUse := 27} = some 76 :=
  by decide +kernel

structure LocalCost where
  qualifiesAsInjectant193 : Bool
  outlay : Nat
  otherwiseAllowableDepreciation : Nat
  deriving Repr,ToJson,FromJson

def depreciationOnly (x : LocalCost) : Option Nat :=
  if x.qualifiesAsInjectant193 && x.otherwiseAllowableDepreciation ≤ x.outlay
  then some x.otherwiseAllowableDepreciation else none

theorem california_depreciation (x : LocalCost) (v : Nat) :
    depreciationOnly x = some v ↔ x.qualifiesAsInjectant193 ∧
    v = x.otherwiseAllowableDepreciation ∧ v ≤ x.outlay := by
  simp [depreciationOnly]; grind
end TaxLaw.MinimumLaw
