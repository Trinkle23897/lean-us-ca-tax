import TaxLaw.BothPremiumLedgers
namespace TaxLaw.DefinitionLaw
open Lean
structure TaxedHolder where
  policy : PairedPolicy
  owner : Personal.Output
  deriving Repr,ToJson
def payerTax (x : Partial) : Except String TaxedHolder := do
 let some p := paymentAndBasis x | throw "Establish life and MEC status, age, investment, California characterization of any rider charge, and exclusion of competing rules."
 let r ← policyReturn x.resident p.bill
 Except.ok ⟨p,r⟩
theorem insured_both_jurisdictions (x : Partial) (v : TaxedHolder) :
 payerTax x=.ok v ↔ PartialCorrect x v.policy ∧ OnTwoReturns x.resident v.policy.bill v.owner := by
  rw [←partial_receipt,←medical_included_once]
  cases a:paymentAndBasis x <;> simp [payerTax,a]
  rename_i p
  cases b:policyReturn x.resident p.bill <;> simp only [Bind.bind,Except.bind] <;> cases v <;>grind
theorem charge_tax_unresolved (x : Partial) (c : Covered) (k : x.funds=.lifeValueChargeForRider c false) :
   ∀ t,payerTax x≠.ok t := by
  intro t h
  have y:=((insured_both_jurisdictions x t).mp h).1.1
  simp [simpleWithdrawal,k,charge_alone_insufficient] at y
end TaxLaw.DefinitionLaw
