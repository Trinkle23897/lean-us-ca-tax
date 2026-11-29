import TaxLaw.SeparatePurchases
namespace TaxLaw.StockExclusionLaw
open Lean
/-- §1392(c) specifies mandatory considerations but does not
    select which of several otherwise eligible areas must be chosen. -/
structure Selection where
 place : Location
 nominator : Sponsors
 remaining1391Eligibility : Bool
 planAndAssurancesConsidered : Bool
 agencyCriteriaApplied : Bool
 deriving Repr,ToJson,FromJson
def enough (x : Selection) :=
 (nomination x.nominator).2 && x.remaining1391Eligibility &&
    x.planAndAssurancesConsidered && x.agencyCriteriaApplied
def considered (x : Selection) :=
 if x.nominator.round != x.place.district.round then none else
    (permittedLocation x.place).map (· && enough x)
theorem same_pool (x : Selection) (v : Bool) :
 considered x=some v ↔ x.nominator.round=x.place.district.round ∧
 ∃ b,permittedLocation x.place=some b ∧
    (v=true ↔ b ∧ (nomination x.nominator).2 ∧ x.remaining1391Eligibility ∧
      x.planAndAssurancesConsidered ∧ x.agencyCriteriaApplied) := by
 unfold considered enough
 cases v <;>cases h:permittedLocation x.place <;>simp [and_assoc] <;>grind
def siteChoice (b : Bool) : Selection :=
 ⟨island 28000,{tribal .first with inReservation:=false,allStates:=true,localOrRecognizedCombination:=true},true,b,true⟩

/-- §1397(c) incorporates similar rules. Use after confirming their
    application to the taxpayer. A successor shares the predecessor
    limit. The output is the allowable wages, before the dollar cap. -/
structure WagesByOther where
 paid : Nat
 otherExpectedPayment : Option Nat
 successor3306b1 : Bool
 predecessorAmount : Nat
 deriving Repr,ToJson,FromJson
def eligiblePay (x : WagesByOther) :=
 let w:=if x.otherExpectedPayment.all (x.paid<·) then x.paid else 0
 (w,if x.successor3306b1 then x.predecessorAmount+w else w)
theorem paid_to_serve (x : WagesByOther) (v : Nat × Nat) :
 some (eligiblePay x)=some v ↔
 v.1=(match x.otherExpectedPayment with | none=>x.paid | some z=>if z≤x.paid then 0 else x.paid) ∧
 v.2=v.1+(if x.successor3306b1 then x.predecessorAmount else 0) := by
 rcases v with ⟨a,b⟩;cases e:x.otherExpectedPayment <;>simp [eligiblePay,e] <;>grind
/-- First share for estate/trust, rest for beneficiaries, before
    personal §38(c) limitations. Exact numerator for each share. -/
def allocated (q : Nat × List Nat) :=
 if q.2.sum>0 then some (q.2.sum,q.2.map (q.1*·)) else none
theorem according_to_income (q : Nat × List Nat) (v : Nat × List Nat) :
 allocated q=some v ↔ v.1>0 ∧ v.1=q.2.sum ∧ v.2=q.2.map (q.1*·) ∧
    v.2.sum=v.1*q.1 := by
 have b:∀ xs:List Nat,(xs.map (q.1*·)).sum=xs.sum*q.1:=by
   intro xs;induction xs with
   | nil=>simp
   | cons a xs ih=>simp [ih,Nat.add_mul,Nat.mul_comm q.1 a]
 rcases v with ⟨n,ys⟩
 simp [allocated];grind
end TaxLaw.StockExclusionLaw
