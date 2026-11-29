import TaxLaw.InsuranceFailureYear
import TaxLaw.AnnuityAdditions
namespace TaxLaw.DefinitionLaw
open Lean
/-- §§72(e)(3),(5),(10),(11) on a live contract, before the annuity
    starting date. This rule presupposes an event governed by those
    paragraphs. Excludes full surrenders, loans, pledges, exchanges,
    reduction recapture and unreported same-year aggregated contracts. -/
structure Payment where
  cashBeforeIgnoringSurrenderCharge : Nat
  investmentBefore : Nat
  received : Nat
  deriving Repr,ToJson,FromJson
structure Ordered where
  taxable : Nat
  investmentRemaining : Nat
  deriving Repr,DecidableEq,ToJson
def incomePortion (isMEC : Bool) (p : Payment) :=
 if isMEC then min p.received (p.cashBeforeIgnoringSurrenderCharge-p.investmentBefore)
 else p.received-p.investmentBefore
def apply72 (qualifiedChargeFederal mec : Bool) (x : Payment) : Option Ordered :=
 if x.received≥x.cashBeforeIgnoringSurrenderCharge then none else
 if qualifiedChargeFederal then some ⟨0,x.investmentBefore-x.received⟩
 else
  let t:=incomePortion mec x
  some ⟨t,x.investmentBefore-(x.received-t)⟩
def Allocated (qualifiedChargeFederal mec : Bool) (x : Payment) (v : Ordered) :=
 x.received<x.cashBeforeIgnoringSurrenderCharge ∧
 ((qualifiedChargeFederal ∧ v.taxable=0 ∧ v.investmentRemaining=x.investmentBefore-x.received) ∨
  (¬qualifiedChargeFederal ∧ v.taxable≤x.received ∧
    v.investmentRemaining+x.received=x.investmentBefore+v.taxable ∧
    (mec → v.taxable=min x.received (x.cashBeforeIgnoringSurrenderCharge-x.investmentBefore)) ∧
    (¬mec → v.taxable=x.received-min x.investmentBefore x.received)))
theorem income_or_cost_first (charged mec : Bool) (x : Payment) (v : Ordered) :
 apply72 charged mec x=some v ↔ Allocated charged mec x v := by
 cases v;cases charged <;>cases mec <;>simp [apply72,Allocated,incomePortion] <;>omega

inductive Distribution where
  | partialCash
  | lifeValueChargeForRider (qualified : Covered) (state72eDistributionSeparatelyEstablished : Bool)
  deriving Repr,ToJson,FromJson
def isCharge : Distribution → Bool
 | .partialCash => false
 | .lifeValueChargeForRider .. => true
def grounds : Distribution → Bool
 | .partialCash => true
 | .lifeValueChargeForRider coverage established => filterPlan coverage && established
theorem charge_alone_insufficient (c : Covered) : grounds (.lifeValueChargeForRider c false)=false := by
 simp [grounds]
end TaxLaw.DefinitionLaw
