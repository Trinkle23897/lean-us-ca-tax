import TaxLaw.SaleOfPartnership
namespace TaxLaw.PropertyPartnerLaw
open Lean
open FirmPartner (Retiring ToSuccessor retire)
structure Liquidation where
 partnershipPaysForEntireExit : Bool
 goodwillInAgreement : Nat
 /-- One class of payments, income-measured or fixed. Property
     allocation is under the regulations including debt relief. -/
 facts : Retiring
 deriving Repr,FromJson,ToJson

def considered (q : Liquidation) :=
 q.partnershipPaysForEntireExit && q.goodwillInAgreement≤q.facts.goodwill &&
    (q.goodwillInAgreement == 0 || q.facts.goodwillAgreement)

def separated (q : Liquidation) :=
 let t := q.facts
 retire {t with goodwillAgreement:=false,goodwill:=t.goodwill-q.goodwillInAgreement,
                propertyOther:=t.propertyOther+q.goodwillInAgreement}

def leave (q : Liquidation) :=
 if considered q then some (separated q) else none

def ExitRule (q : Liquidation) (v : ToSuccessor) :=
 let t:=q.facts
 considered q ∧
 v.property = t.propertyOther +
     (if t.generalPartner && !t.capitalMaterial then q.goodwillInAgreement else t.rawReceivables+t.goodwill) ∧
 v.distributive+v.guaranteed+v.property=t.propertyOther+t.rawReceivables+t.goodwill+t.otherPayments ∧
 (if t.incomeMeasured then v.guaranteed=0 else v.distributive=0) ∧
 v.decedentIncome=(if t.deceased then v.distributive+v.guaranteed else 0)

theorem exit_payment (q : Liquidation) (v : ToSuccessor) :
 leave q=some v ↔ ExitRule q v := by
 by_cases c:considered q=true
 · have hh:q.goodwillInAgreement≤q.facts.goodwill:=by simp [considered] at c;grind
   cases v
   simp only [leave,ExitRule,separated,retire,c,true_and,Option.some.injEq,↓reduceIte,
        Bool.false_eq_true,ToSuccessor.mk.injEq]
   grind
 · simp [leave,ExitRule,c]

def successor (q : Liquidation) := (leave q).map ToSuccessor.decedentIncome
theorem successor_income (q : Liquidation) (v : Nat) :
 successor q=some v ↔ ∃ t, ExitRule q t ∧
   v=(if q.facts.deceased then t.distributive+t.guaranteed else 0) := by
 simp only [successor,Option.map_eq_some_iff,exit_payment]
 constructor
 · rintro ⟨t,h,rfl⟩;exact ⟨t,h,h.2.2.2.2⟩
 · rintro ⟨t,h,rfl⟩;exact ⟨t,h,h.2.2.2.2⟩

def survivor (agreementAmount : Nat) : Liquidation :=
 ⟨true,agreementAmount,FirmPartner.deathExit true⟩
theorem partially_bought :
 leave (survivor 20000) = some ⟨0,70000,120000,70000⟩ ∧
 leave (survivor 50000) = some ⟨0,40000,150000,40000⟩ := by decide +kernel
end TaxLaw.PropertyPartnerLaw
