import TaxLaw.PolicyOnTheReturn
namespace TaxLaw.DefinitionLaw
open Lean
inductive SelectPayee where
 | insured | second | third
 deriving Repr,DecidableEq,ToJson,FromJson
def taxablePayee (which : SelectPayee) (a : SplitLimit) :=
 match which with
 | .insured => a.line26Insured
 | .second => a.line26Second
 | .third => a.line26Third
def careAmounts (k : SelectPayee) (v : SplitLimit × SplitLimit) : Additions :=
 let t:=taxablePayee k v.1+taxablePayee k v.2
 ⟨t,t,0,0⟩
structure Benefits where
 claims : ThreePayees
 resident : WorkingHolder
 policyholder : SelectPayee
 nonEmployerCoverageNoOtherAdjustmentsInEitherCode : Bool
 deriving Repr,ToJson,FromJson
structure Returns8853 where
 twoPeriods : SplitLimit × SplitLimit
 benefitsIncluded : Nat
 owner : Personal.Output
 deriving Repr,ToJson
def resident8853 (x : Benefits) : Except String Returns8853 := do
 if !x.nonEmployerCoverageNoOtherAdjustmentsInEitherCode then throw "Review benefit status and CA adjustments."
 let some s := twoStatements x.claims | throw "Review coverage, period boundaries, allocation, and rounding ties."
 let t := careAmounts x.policyholder s
 let owner ← policyReturn x.resident t
 Except.ok ⟨s,t.grossUS,owner⟩
def Submitted8853 (x : Benefits) (r : Returns8853) :=
  x.nonEmployerCoverageNoOtherAdjustmentsInEitherCode ∧ FullYear x.claims r.twoPeriods ∧
  r.benefitsIncluded=taxablePayee x.policyholder r.twoPeriods.1+taxablePayee x.policyholder r.twoPeriods.2 ∧
  OnTwoReturns x.resident ⟨r.benefitsIncluded,r.benefitsIncluded,0,0⟩ r.owner
theorem allocated_only_to_this_holder (x : Benefits) (r : Returns8853) :
  resident8853 x=.ok r ↔ Submitted8853 x r := by
  simp only [Submitted8853,←separate_statements,←medical_included_once]
  cases w:x.nonEmployerCoverageNoOtherAdjustmentsInEitherCode <;>simp [resident8853,w]
  · intro h;cases h
  cases h:twoStatements x.claims <;>simp
  rename_i s
  cases t:policyReturn x.resident (careAmounts x.policyholder s) <;>
    simp only [Bind.bind,Except.bind] <;> cases r <;> unfold careAmounts at * <;> grind
def policySecond (payment : Nat) : Benefits :=
  ⟨formExample payment,⟨35,100000,true⟩,.second,true⟩
end TaxLaw.DefinitionLaw
