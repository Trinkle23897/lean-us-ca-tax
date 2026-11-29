import TaxLaw.CertifiedPurchase
namespace TaxLaw.FinancingLaw
open Lean
open PersonalCredit
def Receipt25 (x : ConditionalPurchase) (v : Applied25) : Prop :=
 acceptPurchase x ∧ offer x.facts=some v.conditions ∧
 ∃ b, Personal.calculate (returnBefore25 x v.conditions)=.ok b ∧
 let c:=applyCertificate x v.conditions b.federal.line.incomeTaxAfterCredits.toNat
 oldestFirst c v.credit ∧
 (v.deductibleBeforeItemizationUS,v.deductibleBeforeItemizationCA)=
   scheduleAandCA (c,x.interestDuringCoveredPeriod,x.interestDuringCoveredPeriod) ∧
 (returnBefore25 x v.conditions).base.household.mortgageInterest=(v.deductibleBeforeItemizationUS:Int) ∧
 (returnBefore25 x v.conditions).base.household.mortgageInterest+
    (returnBefore25 x v.conditions).base.california.items.mortgageDifference=(v.deductibleBeforeItemizationCA:Int) ∧
 v.owner.california=b.california ∧
 v.owner.netTax=b.federal.line.netTax-v.credit.uses+b.california.netTax

theorem award_before_deductions (x : ConditionalPurchase) (v : Applied25) (ok : buyHome x=.ok v) :
 Receipt25 x v := by
 unfold buyHome at ok
 split at ok <;> try contradiction
 rename_i h
 cases t:offer x.facts <;> simp [t] at ok
 rename_i a
 cases p:Personal.calculate (returnBefore25 x a) <;> simp [p,Except.map] at ok
 rename_i b
 subst v
 let c:=applyCertificate x a b.federal.line.incomeTaxAfterCredits.toNat
 have k:=(spend_before_carry c _).mp rfl
 refine ⟨by simpa using h,t,b,p,k,rfl,?_,?_,rfl,rfl⟩
 · change (↑(x.interestDuringCoveredPeriod-entitlement (singleCertificate x a)):Int)=↑(x.interestDuringCoveredPeriod-(useMCC c).creditBeforeTaxLimit)
   rw [k.1];rfl
 · simp [assignTax,returnBefore25];omega
def homeNet (old : Bool) (rate : Nat) :=
 (buyHome (offerReturn old rate)).toOption.map fun v=>
 (v.conditions.withinPrice,v.credit.uses,v.deductibleBeforeItemizationUS,v.deductibleBeforeItemizationCA,
  v.owner.federal.line.netTax,v.owner.california.netTax,v.owner.netTax)
end TaxLaw.FinancingLaw
