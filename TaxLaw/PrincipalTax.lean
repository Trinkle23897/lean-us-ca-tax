import TaxLaw.MarriedIssuer
import TaxLaw.Imposition
namespace TaxLaw.Norms
open Lean
open StateLiability
def corporateImposition : Norms.Rule :=
  ⟨.plain,"",.plain,"A tax",.imposes,"for each taxable year on the taxable income of every corporation"⟩
def corporateMeasure : Norms.Rule :=
  ⟨.plain,"",.plain,"The amount of the tax imposed by subsection (a)",.shallLaw,"be 21 percent of taxable income"⟩
def salesBase : Norms.Rule :=
  ⟨.plain,"",.plain,"For the privilege of selling tangible personal property at retail a tax",.imposes,"upon all retailers at the rate of 21/2 percent of the gross receipts of any retailer from the sale of all tangible personal property sold at retail in this state on or after August 1, 1933, and to and including June 30, 1935, and at the rate of 3 percent thereafter, and at the rate of 21/2 percent on and after July 1, 1943, and to and including June 30, 1949, and at the rate of 3 percent on and after July 1, 1949, and to and including July 31, 1967, and at the rate of 4 percent on and after August 1, 1967, and to and including June 30, 1972, and at the rate of 33/4 percent on and after July 1, 1972, and to and including June 30, 1973, and at the rate of 43/4 percent on and after July 1, 1973, and to and including September 30, 1973, and at the rate of 33/4 percent on and after October 1, 1973, and to and including March 31, 1974, and at the rate of 43/4 percent thereafter"⟩
def useBase : Norms.Rule :=
  ⟨.plain,"",.plain,"An excise tax",.imposes,"on the storage, use, or other consumption in this state of tangible personal property purchased from any retailer on or after July 1, 1935, for storage, use, or other consumption in this state at the rate of 3 percent of the sales price of the property, and at the rate of 21/2 percent on and after July 1, 1943, and to and including June 30, 1949, and at the rate of 3 percent on and after July 1, 1949, and to and including July 31, 1967, and at the rate of 4 percent on and after August 1, 1967, and to and including June 30, 1972, and at the rate of 33/4 percent on and after July 1, 1972, and to and including June 30, 1973, and at the rate of 43/4 percent on and after July 1, 1973, and to and including September 30, 1973, and at the rate of 33/4 percent on and after October 1, 1973, and to and including March 31, 1974, and at the rate of 43/4 percent thereafter"⟩

def withinCase (f : Force) (applies : Bool) := if applies then yesEntry f true else .outside
theorem ordinary_context (r : Rule) (f : Force) (applies : Bool) (ok : r.valid)
    (ordinary : r.election = false) (plain : r.guard = .plain)
    (meaning : force r.quantifier r.operator = some f) :
    Quoted.interpret (.directive r) (some applies) (conveyed none none) = withinCase f applies := by
  cases applies
  · simp [Quoted.interpret,Quoted.Piece.valid,ok,withinCase]
  · exact legal_finding r ok ordinary plain f meaning

-- Section 11(d) is a referral to §882 for §§11 and 55.
-- The domestic worksheet must not infer that a foreign
-- corporation (or a §11(c) issuer) owes zero.
theorem annual_company (q : Imposition.Company) :
    let ordinary := Imposition.ordinaryCorp q.facts
    Quoted.interpret (.directive corporateImposition) (some ordinary) (conveyed none none) =
      withinCase .affirm ordinary ∧
    Quoted.interpret (.directive corporateMeasure) (some ordinary) (conveyed none none) =
      withinCase .affirm ordinary ∧
    (Imposition.corporate q = .imposed (21*q.taxable) ((21*q.taxable+50)/100) ↔ ordinary) ∧
    (!q.facts.domestic ∧ q.facts.regime = .ordinary →
      Imposition.corporate q = .subjectTo882) := by
  refine ⟨ordinary_context corporateImposition _ _ (by check_words) rfl rfl rfl,
          ordinary_context corporateMeasure _ _ (by check_words) rfl rfl rfl,?_⟩
  simp only [Imposition.corporate,Imposition.normal,Imposition.refer,Imposition.ordinaryCorp]; grind

-- A gross-receipts levy and a use-price levy. Resolve exemptions
-- and §6401 before adding the local and other state components.
def subjectHere (useTax : Bool) (q : Transaction) := taxableEvent useTax q && !excludedSale useTax q
theorem both_base_statutes (q : Transaction) :
    Quoted.interpret (.directive salesBase) (some (subjectHere false q)) (conveyed none none) =
      withinCase .affirm (subjectHere false q) ∧
    Quoted.interpret (.directive useBase) (some (subjectHere true q)) (conveyed none none) =
      withinCase .affirm (subjectHere true q) ∧
    baseLevy false q = (if subjectHere false q then q.receiptsCents * rate false q.day.stamp else 0) ∧
    baseLevy true q = (if subjectHere true q then q.salesPriceCents * rate true q.day.stamp else 0) ∧
    (q.exemptUse6401 → baseLevy true q = 0) := by
  refine ⟨ordinary_context salesBase _ _ (by check_words) rfl rfl rfl,
          ordinary_context useBase _ _ (by check_words) rfl rfl rfl,rfl,rfl,?_⟩
  intro h; simp [baseLevy,excludedSale,h]
end TaxLaw.Norms
