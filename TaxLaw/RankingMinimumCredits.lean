import TaxLaw.LossReading
import TaxLaw.BooksBoth
import TaxLaw.Households
import TaxLaw.ReadingGroup
namespace TaxLaw.MinimumLaw
open Lean
open Minimum (Regime Other Year Credit before balance headroom)
open LossReading (History53)
deriving instance Repr,ToJson,FromJson for Other
deriving instance Repr,ToJson,FromJson for History53

/-- This is the limit *under §53(c)*. A separate, tighter limit
    may result from §17039 net tax or the franchise tax floor. -/
def ruleFor (ca company : Bool) : Regime :=
 if ca then (if company then .californiaCompany else .californiaPerson)
 else (if company then .federalCompany else .federalPerson)
def rank (ca company : Bool) (c : Other) :=
 before (ruleFor ca company) c
theorem applied_in_priority (ca company : Bool) (c : Other) (v : Bool) :
 some (rank ca company c)=some v ↔ (v=true ↔
    (ca=false ∧ c.usSubpart∈["A","B","D","E","F"]) ∨
    (ca ∧ ¬c.belowTentative ∧ (company ∨ ¬c.ca17039a7))) := by
 rw [Option.some.injEq,Bool.eq_iff_iff]
 cases ca <;>cases company <;>simp [rank,ruleFor,before,iff_comm]
def priorAmount (r : Regime) (x : History53) :=
 ((x.previousCredits.filter (before r)).map (·.amount)).sum
def usable (r : Regime) (x : History53) :=
 headroom r x.regular (priorAmount r x) x.sec59A x.tentative
structure PriorYears where
 history : History53
 completeOneRowPerTaxYearAndCreditClassificationsVerified : Bool
 limitFromOtherRules : Nat
 deriving Repr,ToJson,FromJson
def sameTaxpayer (ca : Option Bool) (h : History53) :=
 ca.all (·==h.corporation)
def creditRule (ca : Option Bool) (x : PriorYears) :=
 ruleFor ca.isSome x.history.corporation
def creditFacts (ca : Option Bool) (x : PriorYears) :=
 x.completeOneRowPerTaxYearAndCreditClassificationsVerified &&
 sameTaxpayer ca x.history && decide (x.history.years.map Year.began).Nodup
def availablePrior (ca : Option Bool) (x : PriorYears) : Option Credit :=
 if !creditFacts ca x then none else
  let r:=creditRule ca x
  let statutory:=LossReading.allowed r x.history
  some (Minimum.credit statutory.starting (min statutory.allowed x.limitFromOtherRules))

def ResultFor (ca : Option Bool) (x : PriorYears) (c : Credit) :=
 let h:=x.history
 let r:=creditRule ca x
 creditFacts ca x ∧ c.starting=(balance r 2025 h.years).toNat ∧
 c.allowed+c.remaining=c.starting ∧ c.allowed≤usable r h ∧ c.allowed≤x.limitFromOtherRules ∧
 (c.remaining=0 ∨ c.allowed=usable r h ∨ c.allowed=x.limitFromOtherRules)
theorem first_limit_reached (ca : Option Bool) (x : PriorYears) (v : Credit) :
 availablePrior ca x=some v ↔ ResultFor ca x v := by
 cases v; unfold availablePrior ResultFor usable priorAmount LossReading.allowed Minimum.credit
 simp;grind
theorem signed_person_and_company (ca co : Bool) (y : Year) :
 Minimum.entry (ruleFor ca co) 2025 y =
 if (if !ca && co then 2023 else 1987)≤y.began ∧ y.began<2025
 then (y.imposed:Int)-(if co then 0 else (y.hypothetical:Int))-y.allowable else 0 := by
 cases ca <;> cases co <;> simp [ruleFor,Minimum.entry,Minimum.adjusted,Minimum.since]

def historyOf (company : Bool) : PriorYears :=
 ⟨⟨company,[⟨2016,2000,2500,0⟩,⟨2024,12000,1000,1500⟩],
   [⟨500,"D",true,false⟩,⟨500,"A",false,false⟩],16000,2000,6000⟩,true,16000⟩
end TaxLaw.MinimumLaw
