import TaxLaw.ClergyService
namespace TaxLaw.ProtectedLaw
open Lean
def MinistryReturn (x : ChurchEmployee) (v : ClergyReturn) : Prop :=
 atHome false x.home=some v.federalExclusion ∧
 atHome true x.home=some v.californiaExclusion ∧
 v.return2025.federal.line.seTax=SE.tax v.pay ∧
 v.return2025.federal.line.additionalMedicare=v.pay.additionalMedicare ∧
 v.pay.first.profit=(if active4361 x then 0 else earnedCompensation x) ∧
 v.return2025.federal.line.agi+v.federalExclusion+SE.adjustment v.pay=earnedCompensation x ∧
 v.return2025.california.worldAGI+v.californiaExclusion+SE.adjustment v.pay=earnedCompensation x ∧
 v.return2025.netTax=v.return2025.federal.line.netTax+v.return2025.california.netTax
theorem rent_and_payroll (x : ChurchEmployee) (v : ClergyReturn) (r : clergy x=.ok v) :
 MinistryReturn x v := by
 unfold clergy at r
 obtain ⟨w,r⟩:=acceptOnly r
 obtain ⟨p,_,r⟩:=ExclusionLaw.successfulStep r
 obtain ⟨t,_,r⟩:=ExclusionLaw.successfulStep r
 obtain ⟨z,r⟩:=acceptOnly r
 cases Except.ok.inj r
 simp only [MinistryReturn,atHome,payroll_basis]
 simp [ministerAGI] at w z;grind
set_option synthInstance.maxSize 8192
set_option maxRecDepth 100000
theorem fair_value_and_approval :
 clergyNet 24000 false=some (24000,31000,19075,101463,94463,32849,4544,37393) ∧
 clergyNet 31000 false=some (31000,31000,19075,94463,94463,31309,4544,35853) ∧
 clergyNet 24000 true=some (24000,31000,0,111000,104000,15875,5428,21303) := by decide +kernel
end TaxLaw.ProtectedLaw
