import TaxLaw.GroupOnBothReturns
import TaxLaw.WaterDiscovery
namespace TaxLaw.CompanyGroupLaw
open Lean
open Multistate (Member functional validShare insideUS)
open California.Enterprise (Factor)

/-- 18 CCR §25110(d)(2)(B). Zero *worldwide* removes a factor.
    A real factor with zero U.S. amount still counts. -/
def activeFactors (x : Member) :=
    [x.usProperty,x.usPayroll,x.usSales].filter (fun f => f.total>0)

def sumRatios : List Factor → Factor
    | [] => ⟨0,1⟩
    | f::rest =>
      let r := sumRatios rest
      ⟨f.here*r.total + r.here*f.total,r.total*f.total⟩

def usAverage (x : Member) : Factor :=
    let factors := activeFactors x
    let r := sumRatios factors
    ⟨r.here,r.total*factors.length⟩

def allWithin (x : Member) : Option Bool :=
    if Multistate.domestic x then some true else
    if x.bank then some false else
    if [x.usProperty,x.usPayroll,x.usSales].all (fun f => f.here≤f.total) &&
        !(activeFactors x).isEmpty then
      some (decide (5*(usAverage x).here≥(usAverage x).total))
    else none

def hasWhole (x : Member) : Prop :=
    x.discOrExportTrade ∨ (insideUS x.territory ∧ ¬x.election931to934)

theorem fifth_of_available_factors (x : Member) (v : Bool) :
    allWithin x=some v ↔
      (hasWhole x ∧ v) ∨ (¬hasWhole x ∧ x.bank ∧ ¬v) ∨
      (¬hasWhole x ∧ ¬x.bank ∧ (∀ f∈[x.usProperty,x.usPayroll,x.usSales],f.here≤f.total) ∧
       activeFactors x≠[] ∧ (v ↔ (usAverage x).total≤5*(usAverage x).here)) := by
   have home : Multistate.domestic x ↔ hasWhole x := by simp [Multistate.domestic,hasWhole]
   cases b : Multistate.domestic x <;> cases c : x.bank <;>
     simp [allWithin,b,c,←home] <;> grind

theorem absent_payroll (x : Member) (nonePaid : x.usPayroll.total=0)
   (property : x.usProperty.total>0) (sales : x.usSales.total>0) :
   (usAverage x).here=x.usProperty.here*x.usSales.total+x.usSales.here*x.usProperty.total ∧
   (usAverage x).total=x.usSales.total*x.usProperty.total*2 := by
   simp [usAverage,activeFactors,property,nonePaid,sales,sumRatios]

structure RelatedDividend where
  recipientIncluded : Bool
  votes : Factor
  sameGeneralLine : Bool
  purchaseAndSupplyBothDirections : List Factor
  deriving Repr,ToJson,FromJson

def presumedBusiness (x : RelatedDividend) : Option Bool :=
  if validShare x.votes && x.purchaseAndSupplyBothDirections.all validShare then
    some (x.recipientIncluded && functional x.votes x.sameGeneralLine x.purchaseAndSupplyBothDirections)
  else none

theorem business_presumption (x : RelatedDividend) (v : Bool) :
   presumedBusiness x=some v ↔ validShare x.votes ∧
      (∀ f∈x.purchaseAndSupplyBothDirections,validShare f) ∧
      (v ↔ x.recipientIncluded ∧ ((x.sameGeneralLine ∧ x.votes.total<2*x.votes.here) ∨
        ∃ f∈x.purchaseAndSupplyBothDirections,15*f.total≤100*f.here)) := by
   simp [presumedBusiness]
   rw [Bool.eq_iff_iff (b:=v)]
   simp [functional,Multistate.significant];grind

def missingPayroll (absent : Bool) : Member :=
   {Multistate.abroad 2000 false with usPayroll:=⟨0,if absent then 0 else 100⟩}

def inputSeller (bp : Nat) : RelatedDividend :=
    ⟨true,⟨50,100⟩,true,[⟨bp,10000⟩]⟩
end TaxLaw.CompanyGroupLaw
