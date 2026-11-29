import TaxLaw.PublicationAndReturn
import TaxLaw.Incorporator
namespace TaxLaw.ExchangeGainLaw
open Lean
/-- The plan and §351/361 eligibility are established apart from
    the assumption of liabilities. A (b) money amount enters the
    separate recognition rules, without also triggering (c). -/
inductive Plan where
 | section351 | dDistributingUnder355 | other361
 deriving Repr,ToJson,FromJson,DecidableEq
structure PlanLiability where
 plan : Plan
 amount : Reorg.Assumed
 basis : Nat
 gReorganizationNoFormerOwnerTakesForStock : Bool
 capitalAssetOnly : Bool
 deriving Repr,ToJson,FromJson
def wellFormed (q : PlanLiability) :=
 let a:=q.amount
 a.otherPayerAgreedAndExpected≤a.nonrecourse &&
   a.deductibleThatCreatedBasis≤a.paymentDeductibleOr736a && a.paymentDeductibleOr736a≤Reorg.liability a
def counts (q : PlanLiability) :=
 Reorg.liability q.amount - (if q.plan==.section351 then Reorg.excludedDebt q.amount else 0)
def canExceed (q : PlanLiability) :=
 q.plan != .other361 && !q.gReorganizationNoFormerOwnerTakesForStock && !q.amount.taxAvoidanceOrNoBusinessPurpose
structure Effect where
 money : Nat
 capital : Nat
 noncapital : Nat
 deriving Repr,ToJson,DecidableEq
def planDebt (q : PlanLiability) :=
 if wellFormed q then
    let m:=(Reorg.excessDebt q.amount q.basis).1
    let n:=if canExceed q then counts q-q.basis else 0
    some (if q.capitalAssetOnly then Effect.mk m n 0 else Effect.mk m 0 n)
 else none
def NotTwice (x : PlanLiability) (v : Effect) :=
 wellFormed x ∧
 v.money=(if x.amount.taxAvoidanceOrNoBusinessPurpose then Reorg.liability x.amount else 0) ∧
 v.capital+v.noncapital=(if canExceed x then counts x-x.basis else 0) ∧
 (v.money>0 → v.capital+v.noncapital=0) ∧
 (if x.capitalAssetOnly then v.noncapital=0 else v.capital=0)
theorem money_or_excess (p : PlanLiability) (v : Effect) :
 planDebt p=some v ↔ NotTwice p v := by
 rcases v with ⟨a,b,d⟩
 cases t:p.capitalAssetOnly <;>cases k:p.amount.taxAvoidanceOrNoBusinessPurpose <;>
   simp [planDebt,Reorg.excessDebt,NotTwice,t,k,canExceed] <;>grind
def burden (x : Bool × Bool) := !x.1 || x.2
theorem minimum_evidence (x : Bool × Bool) (v : Bool) :
 some (burden x)=some v ↔ (v=false ↔ x.1 ∧ ¬x.2) := by
 cases v <;>simp [burden] <;>grind
def takenDebt (p : Plan) : PlanLiability :=
 ⟨p,⟨18000,47000,10000,6000,8000,1200,false⟩,52000,false,true⟩
theorem not_both_exchanges :
 planDebt (takenDebt .section351)=some ⟨0,200,0⟩ ∧
 planDebt (takenDebt .dDistributingUnder355)=some ⟨0,7000,0⟩ ∧
 planDebt (takenDebt .other361)=some ⟨0,0,0⟩ := by decide +kernel
structure DebtRegulation where
 neededForAssumedDebt : Bool
 neededFor362d : Bool
 appropriateElsewhereInTitle : Bool
 deriving Repr,ToJson,FromJson
def rulesOnDebt (d : DebtRegulation) :=
 (d.neededForAssumedDebt || d.neededFor362d,d.appropriateElsewhereInTitle)
theorem necessary_and_optional (d : DebtRegulation) (v : Bool × Bool) :
 some (rulesOnDebt d)=some v ↔
    (v.1=true ↔ d.neededForAssumedDebt ∨ d.neededFor362d) ∧ v.2=d.appropriateElsewhereInTitle := by
 rcases v with ⟨a,b⟩;simp [rulesOnDebt];grind
end TaxLaw.ExchangeGainLaw
