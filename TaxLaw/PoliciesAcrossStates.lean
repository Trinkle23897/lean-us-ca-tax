import TaxLaw.ExchangeOfClaims
namespace TaxLaw.ExchangeGainLaw
open Lean
open Disposition (Book Policy Economics)
/-- Classify an otherwise qualifying insurance-company contract.
    If the long-term-care rider is the only possible impediment,
    §844 removes it for federal life and annuity contracts. It
    does not change the state classification. -/
inductive FormOfPayment where
 | notOrdinarilyFullDuringLife | installmentsOnly | mayBePaidInFull
 deriving Repr,ToJson,FromJson,DecidableEq
structure Contract where
 insuranceCompany : Bool
 dependsPartlyOnLife : Bool
 form : FormOfPayment
 riderSoleObstacle : Bool
 qualifiesDespiteRiderIndependently : Option Bool
 qualifiedStandaloneLTC : Bool
 deriving Repr,ToJson,FromJson
def classify : FormOfPayment → Policy
 | .notOrdinarilyFullDuringLife=>.life
 | .installmentsOnly=>.annuity
 | .mayBePaidInFull=>.endowment
def standard (ca : Bool) (s : Contract) :=
 !s.riderSoleObstacle || (!ca && s.form != .mayBePaidInFull)
def contract (ca : Bool) (s : Contract) : Option (Option Policy) :=
 if s.qualifiedStandaloneLTC then some (if ca then none else some .qualifiedLongTermCare)
 else if !s.insuranceCompany || !s.dependsPartlyOnLife then some none
 else if standard ca s then some (some (classify s.form)) else
    s.qualifiesDespiteRiderIndependently.map (fun ok=>if ok then some (classify s.form) else none)
theorem rider_and_standalone (ca : Bool) (s : Contract) (v : Option Policy) :
 contract ca s=some v ↔
 (if s.qualifiedStandaloneLTC then v=(if ca then none else some .qualifiedLongTermCare)
  else if s.insuranceCompany && s.dependsPartlyOnLife then
   (standard ca s ∨ s.qualifiesDespiteRiderIndependently.isSome) ∧
   v=(if standard ca s || s.qualifiesDespiteRiderIndependently==some true then some (classify s.form) else none)
  else v=none) := by
 cases e:s.qualifiesDespiteRiderIndependently <;>simp [contract,e] <;>grind

/-- Post-2009 exchanges and qualifying contract dates. Establish
    continuing insured, obligee and regulatory restrictions, and
    that this is a true exchange, before using the §1031 ledger. -/
structure Policies where
 before : Contract
 after : Contract
 regularPaymentsBeginNoLater : Bool
 sameInsured : Bool
 sameObligees : Bool
 foreignBar : Bool
 applicableDatesAndOneExchange : Bool
 economics : Economics
 deriving Repr,ToJson,FromJson
def allowed (x : Policies) (p q : Policy) :=
 Disposition.exchangeable p q x.regularPaymentsBeginNoLater &&
  x.sameInsured && !x.foreignBar && (!(p==.annuity && q==.annuity) || x.sameObligees)
def QualifyingPair (x : Policies) (p q : Policy) :=
 x.sameInsured ∧ ¬x.foreignBar ∧
 (p=.life ∨ q=.qualifiedLongTermCare ∨
  (p=.endowment ∧ (q=.annuity ∨ q=.endowment ∧ x.regularPaymentsBeginNoLater)) ∨
  (p=.annuity ∧ q=.annuity ∧ x.sameObligees))
theorem insurance_matrix (x : Policies) (p q : Policy) :
 allowed x p q ↔ QualifyingPair x p q := by
 cases p <;>cases q <;>simp [QualifyingPair,allowed,Disposition.exchangeable] <;>grind
def pairType (x : Policies) (a b : Option Policy) :=
 a.any fun p=>b.any (allowed x p)
def switch (ca : Bool) (x : Policies) : Option (Option Book) :=
 if x.applicableDatesAndOneExchange then
  (contract ca x.before).bind fun a=> (contract ca x.after).map fun b=>
    if pairType x a b then some (Disposition.compute x.economics true) else none
 else none
theorem not_symmetric (ca : Bool) (x : Policies) (v : Option Book) :
 switch ca x=some v ↔ x.applicableDatesAndOneExchange ∧
   ∃ a b, contract ca x.before=some a ∧ contract ca x.after=some b ∧
     InRule (∃ p q,a=some p ∧ b=some q ∧ QualifyingPair x p q) x.economics v := by
 have e:∀ a b,pairType x a b ↔ ∃ p q,a=some p ∧ b=some q ∧ QualifyingPair x p q:=by
   intro a b; cases a <;>cases b <;>simp [pairType,insurance_matrix]
 unfold switch
 split
 · rename_i h
   simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff,nonrecognition,InRule,e,h,true_and]
   grind
 · grind
def incomePolicy : Contract := ⟨true,true,.installmentsOnly,false,none,false⟩
def careContract : Policies :=
 ⟨incomePolicy,{incomePolicy with qualifiedStandaloneLTC:=true},true,true,true,false,true,⟨70000,9000,54000⟩⟩
end TaxLaw.ExchangeGainLaw
