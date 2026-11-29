import TaxLaw.OptionalReturn
namespace TaxLaw.OptionalSales
open Lean
open TaxCode.Individual

theorem included_once (x : Joint) (r : Return) (ok : joint x = .ok r)
    (selected : x.sales.election = .table) :
    ∃ li taxes, x.taxpayer.localTaxes? = some li ∧ r.taxes.events.localTaxes? = some taxes ∧
      taxes.federalBeforeCap = (SALT.split li).domesticProperty +
        finalDollars (totalSales r.worksheet.parts (line7 x.sales.charges)) ∧
      taxes.stateBeforeLimit = (SALT.split li).stateBeforeLimit ∧
      r.worksheetFacts.agi = r.taxes.federal.line.agi ∧
      (r.worksheet.parts.map Part.weight).sum = 365 ∧
      (r.taxes.federal.audit.itemizing = true →
        r.taxes.federal.audit.line2a.toNat = r.deductibleUSIfItemizing) ∧
      r.taxes.netTax = r.taxes.federal.line.netTax+r.taxes.california.netTax := by
  obtain ⟨p,l,a,_,_,w,_,m,lim,_⟩ := results _ _ ok
  have t := traceable _ _ w
  simp only [agree,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at m
  let li := submitted x l r.worksheet
  have eq : (SALT.split li).federalBeforeCap =
      (SALT.split l).domesticProperty + r.worksheet.tableDollars := by
    simp only [SALT.split,li,submitted,only_one,selected,reduceCtorEq,↓reduceIte]
  refine ⟨l,SALT.split li,a,m.1.1.2,?_,rfl,?_,t.2.2.1,?_,m.2⟩
  · rw [eq,t.2.2.2.1]
  · exact congrArg Facts.agi m.1.1.1.symm
  · intro it
    rw [lim]; grind

/-- Federal cost allocation for elected home tax only after confirming
    the full amount can be attributed to this specific eligible project.
    When the overall cap binds refuse an automatic allocation. -/
def homeBasis (r : Return) (taxInclusiveCents : Nat) (singleQualifiedProject : Bool) : Option Nat := do
  let paid ← r.taxes.events.localTaxes?
  if !singleQualifiedProject || r.homeSalesCentsForBasisReview > taxInclusiveCents ||
    (r.homeSalesCentsForBasisReview > 0 && r.deductibleUSIfItemizing < paid.federalBeforeCap)
    then none else some (taxInclusiveCents-r.homeSalesCentsForBasisReview)

theorem cannot_double_count (r : Return) (gross : Nat) (verified : Bool) (basis : Nat)
    (h : homeBasis r gross verified = some basis) :
    verified ∧ basis + r.homeSalesCentsForBasisReview = gross := by
  cases e : r.taxes.events.localTaxes? with
  | none => simp [homeBasis,e] at h
  | some t => simp [homeBasis,e] at h; grind
end TaxLaw.OptionalSales
