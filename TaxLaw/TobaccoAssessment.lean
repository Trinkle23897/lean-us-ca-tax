import TaxLaw.IndustryFees
namespace TaxLaw.TobaccoLaw
open SourceReading Procedure Merchants Lean
structure Offense where
  violationWithin5761a : Bool
  unpaidWhenDueCents : Nat
  covered5761c : Bool
  excepted5704bd : Bool
  withinPersonalCategoryD2 : Bool
  deliverySale : Bool
  articleTaxCents : Nat
  alternativeListedAssessableFromSamePerson : Bool
  deriving Repr,ToJson,FromJson
def personal (q : Offense) := q.withinPersonalCategoryD2 && !q.deliverySale
def sectionC (q : Offense) :=
 if q.covered5761c && !q.excepted5704bd && !personal q then max 100000 (5*q.articleTaxCents) else 0
structure Assessment where
  civilCents : Nat
  unpaidPenaltyTimes20Cents : Nat
  exportViolationCents : Nat
  deriving DecidableEq,Repr,ToJson
def sanctions (q : Offense) : Assessment :=
 let c := sectionC q
 let suppressed := q.unpaidWhenDueCents>0 || c>0 || q.alternativeListedAssessableFromSamePerson
 ⟨if q.violationWithin5761a && !suppressed then 100000 else 0,q.unpaidWhenDueCents,c⟩
theorem civil_suppressed (q : Offense) (h : 0 < sectionC q ∨ 0 < q.unpaidWhenDueCents) :
  (sanctions q).civilCents = 0 := by rcases h with h|h <;> simp [sanctions,h]
theorem delivery_not_personal (q : Offense) (h : q.deliverySale) : personal q = false := by
  simp [personal,h]
def sampleBreach (tax : Nat) : Offense := ⟨true,6000,true,false,false,true,tax,false⟩
def possessionTax : Article "US:5751" :=
  ⟨direct (fun p : Bool × Nat => p.1)
    (fun (_possessedInViolationA1OrA2,taxOnArticles) => taxOnArticles)⟩
def markFraud : Article "US:5752" :=
  ⟨onFacts (fun p : Bool × Bool => let (proscribedInterference,intentDefraud) := p
    proscribedInterference && intentDefraud)⟩
def domesticSaleBar : Article "US:5753" :=
  ⟨onFacts (fun q : Bool × Nat × Nat × Nat =>
    let (forfeitedCondemnedOrAbandoned,expectedPrice,dueTax,saleExpenses) := q
    forfeitedCondemnedOrAbandoned && expectedPrice<dueTax+saleExpenses)⟩
def labelRulesApply : Article "US:5754" :=
  ⟨onFacts (fun q : Offense × Bool × Bool =>
    let (caseFacts,madeHere,hadRequiredExportLabel) := q
    madeHere && hadRequiredExportLabel && !personal caseFacts)⟩
def civil : Article "US:5761" :=
  ⟨onFacts sanctions⟩
def criminal : Article "US:5762" :=
  ⟨direct (fun q : Bool × Bool × Bool => q.1)
    (fun (_,listedA,intentDefraud) => if listedA && intentDefraud then (10000,5) else (1000,1))⟩
def property : Article "US:5763" :=
  ⟨onFacts (fun q : Bool × Bool × Bool =>
    let (possessionAfterRemoval,intentDefraud,propertyCovered7302) := q
    (possessionAfterRemoval && intentDefraud) || propertyCovered7302)⟩
def needReview (o : Option α) : Except String α :=
 match o with
 | some x => .ok x
 | none => .error "Review tax event, date, place of use, local rate or classification."
def rolls (x : Lot) : Except String Charges := do
 match x.item with
 | .roll r _ =>
   if r.thousandWeightMilliPounds == 0 || r.lengthHundredthInches == 0 then
     throw "Supply verified weight and length for a uniform lot"
 | .sheets _ n _ =>
   if n == 0 then throw "Supply the length of each sheet"
 | _ => pure ()
 needReview (assess x)
def checkSale (x : Checkout) := needReview (retailTotal x)
def charge (x : Premises) := needReview (occupation x)
end TaxLaw.TobaccoLaw
