import TaxLaw.AccumulatedAdjustments
namespace TaxLaw.SubSLaw
open Lean
/-- Distribution described in §301(c); one block, no prior
    taxed income. AAA and E&P are allocable amounts after
    year-end adjustments. -/
structure Payout where
 allocatedAAA : Nat
 accumulatedEP : Nat
 value : Nat
 basisAfterIncomeAdjustments : Nat
 electDividendsFirst : Bool
 recipientsInYear : List Nat
 allConsents : List Nat
 deriving Repr,ToJson,FromJson
def firstEP (x : Payout) := x.electDividendsFirst && x.recipientsInYear.all x.allConsents.contains
def statement (x : Payout) : SmallFirm.Distribution :=
 ⟨x.allocatedAAA,x.accumulatedEP,x.value,firstEP x⟩
structure Amounts where
 dividendsFirst : Bool
 dividend : Nat
 excludedAgainstStock : Nat
 saleOrExchange : Nat
 deriving Repr,DecidableEq,ToJson
def actualCash (x : Payout) :=
 let (e,r,_):=SmallFirm.payout (statement x)
 Amounts.mk (firstEP x) e (min r x.basisAfterIncomeAdjustments) (r-x.basisAfterIncomeAdjustments)
def Treatment (x : Payout) (v : Amounts) :=
 (v.dividendsFirst=true ↔ x.electDividendsFirst ∧ ∀ i∈x.recipientsInYear,i∈x.allConsents) ∧
 v.dividend=(if v.dividendsFirst then min x.value x.accumulatedEP else min (x.value-x.allocatedAAA) x.accumulatedEP) ∧
 v.dividend+v.excludedAgainstStock+v.saleOrExchange=x.value ∧
 v.excludedAgainstStock=min x.basisAfterIncomeAdjustments (x.value-v.dividend)
theorem no_debt_offset (x : Payout) (v : Amounts) :
 some (actualCash x)=some v ↔ Treatment x v := by
 have m : firstEP x=true ↔ x.electDividendsFirst ∧ ∀ i∈x.recipientsInYear,i∈x.allConsents:=by simp [firstEP]
 rcases v with ⟨b,a,c,d⟩
 rw [Treatment,←m]
 cases b <;>cases w:firstEP x <;>
  simp [actualCash,SmallFirm.payout,SmallFirm.epLayer,statement,w] <;>omega
def cashS (complete : Bool) : Payout :=
 ⟨13000,20000,24000,9500,true,[2,5],if complete then [2,5] else [2]⟩
def paidToOwner (x : SoleS) : Payout :=
 ⟨0,0,x.cash,x.openingStock+profit false x,false,[1],[]⟩
theorem cash_reduces_only_stock (x : SoleS) (h : factsComplete x) :
 actualCash (paidToOwner x)=⟨false,0,x.cash,0⟩ := by
 simp only [factsComplete,Bool.and_eq_true,decide_eq_true_eq] at h
 simp [actualCash,paidToOwner,SmallFirm.payout,SmallFirm.epLayer,statement,firstEP];omega
end TaxLaw.SubSLaw
