import TaxLaw.ContingentPension
namespace TaxLaw.ProtectedLaw
open Lean
open Uniform
-- Common cost for both taxes, a single taxpayer claiming federal
-- retired pay. No other pensions or additional basis differences.
structure Sailor where
 before : Personal.Input
 branch : Service
 confirmedCommonCostAndOnlyRetiredPay : Bool
 detail : Retainer
 deriving Repr,ToJson,FromJson
structure Retiree where
 chapter73AndRecovered : Nat
 cost : Pension.Recovery
 taxes : Uniform.Report
 deriving Repr,ToJson
def retirementProposition (x : Sailor) (w : Retiree) : Claimed :=
 ⟨2025,x.before.base.household.filing,w.taxes.owner.federal.line.agi,.uniform x.branch true,w.cost.included⟩
def retiredWithCost (x : Sailor) : Except String Retiree := do
 let some pair:=retainer122 x.detail | throw "Verify section 122 recovery and prior amounts"
 let t ← Uniform.calculate ⟨x.before,.uniform x.branch true,pair.2.included,x.confirmedCommonCostAndOnlyRetiredPay⟩
 let w : Retiree:=⟨pair.1,pair.2,t⟩
 if qualifiedPay false (retirementProposition x w) != some (t.stateExclusion,20301201) ||
   t.owner.federal.line.netTax + t.owner.california.netTax != t.owner.netTax then
   throw "Verify service, filing and federal adjusted gross income for California"
 return w
def TwoPensions (x : Sailor) (w : Retiree) : Prop :=
 retainer122 x.detail=some (w.chapter73AndRecovered,w.cost) ∧
 qualifiedPay false (retirementProposition x w)=some (w.taxes.stateExclusion,20301201) ∧
 w.taxes.owner.federal.line.netTax + w.taxes.owner.california.netTax=w.taxes.owner.netTax
theorem cost_before_ceiling (x : Sailor) (w : Retiree) (r : retiredWithCost x=.ok w) :
 TwoPensions x w := by
 unfold retiredWithCost at r
 split at r <;> try contradiction
 obtain ⟨y,_,r⟩:=ExclusionLaw.successfulStep r
 obtain ⟨c,r⟩:=acceptOnly r
 cases Except.ok.inj r
 simp [TwoPensions] at *;grind
def deposit (n : Nat) : Sailor := ⟨(retired 0).beforePay,.armedForces,true,⟨true,900,25001,0,2000,2000-n⟩⟩
def sailorNet (n : Nat) := (retiredWithCost (deposit n)).toOption.map fun w =>
 (w.cost.used,w.cost.included,w.taxes.stateExclusion,w.taxes.owner.federal.line.netTax,
   w.taxes.owner.california.netTax,w.taxes.owner.netTax)
end TaxLaw.ProtectedLaw
