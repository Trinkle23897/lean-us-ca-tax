import TaxLaw.OptionalCases
import TaxLaw.ListedRule
namespace TaxLaw.OptionalSales
open Lean
theorem components_and_return (x : Joint) (r : Return)
    (ok : joint x = .ok r) (method : x.sales.election = .table) :
    let ps := r.worksheet.parts
    let t := stateAndLocal ps
    let specifiedAmount := (line7 x.sales.charges : Int) * t.den
    let tableAmount := 100*t.num
    Lists.read (.quantity .sum) [30,31]
      ⟨some true,.amounts (100*t.den) [(30,specifiedAmount),(31,tableAmount)]⟩ =
      .resolved (.amount ⟨specifiedAmount+tableAmount,100*t.den⟩) ∧
    ∃ l a, x.taxpayer.localTaxes? = some l ∧ r.taxes.events.localTaxes? = some a ∧
      a.federalBeforeCap = (SALT.split l).domesticProperty +
        finalDollars (Rat.normalize (specifiedAmount+tableAmount) (100*t.den)
          (by have := t.den_pos; omega)) ∧
      a.stateBeforeLimit = (SALT.split l).stateBeforeLimit := by
  dsimp only
  constructor
  · have h := (stateAndLocal r.worksheet.parts).den_pos
    simp [Lists.read,Lists.select,Lists.Values.positions,Lists.amount,Lists.Operator.arityOk,
          show 100*(stateAndLocal r.worksheet.parts).den ≠ 0 by omega]
  · obtain ⟨a,b,p,q,r,z,_⟩ := included_once _ _ ok method
    exact ⟨a,b,p,q,r,z⟩

def closingFacts (x : SALT.Transfer) (cash : Bool) : Lists.Evidence :=
  ⟨some true,.checks [(59,some cash),(60,some (x.isSeller != x.sellerLiableOrHeldWhenLienIfNeither))]⟩

theorem deed (x : SALT.Transfer) (cash : Bool) :
    let deemed := cash && x.isSeller != x.sellerLiableOrHeldWhenLienIfNeither
    Lists.read (.logic .allOf) [59,60] (closingFacts x cash) =
      .resolved (.test (.condition deemed)) ∧
    (deemed → SALT.imputedPayment x = some x.sale) ∧
    (cash ∧ ¬deemed → SALT.imputedPayment x = x.paidOn) := by
  constructor
  · simp only [closingFacts]
    cases cash <;> cases x.isSeller <;> cases x.sellerLiableOrHeldWhenLienIfNeither <;> decide +kernel
  · unfold SALT.imputedPayment; grind
end TaxLaw.OptionalSales
