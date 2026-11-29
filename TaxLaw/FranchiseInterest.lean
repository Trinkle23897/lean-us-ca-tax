import TaxLaw.PollutionAndRecapture
namespace TaxLaw.BondLaw
open Lean
structure Contribution where
 chapter2 : Bool
 bondInterestReceived : Nat
 alreadyOrdinaryFederal : Nat
 deriving Repr,FromJson,ToJson
-- No ruling on Chapter 3 taxability. A successful none
-- means only that this particular Chapter 2 inclusion is absent.
def addCoupon (x : Contribution) : Option (Option (Nat × Nat)) :=
 if !x.chapter2 then some none
 else if x.alreadyOrdinaryFederal>x.bondInterestReceived then none
 else some (some (x.bondInterestReceived,x.bondInterestReceived-x.alreadyOrdinaryFederal))
theorem all_issuers (x : Contribution) (v : Option (Nat × Nat)) :
 addCoupon x=some v ↔ match v with
 | none=>¬x.chapter2
 | some (full,extra)=>x.chapter2 ∧ full=x.bondInterestReceived ∧ extra+x.alreadyOrdinaryFederal=full := by
 cases v with
 | none=>simp [addCoupon]
 | some p=>cases p;simp [addCoupon];grind


def notInBase (x : Bool × Nat) := if x.1 then x.2 else 0
theorem even_without_receipt (x : Bool × Nat) (v : Nat) :
 some (notInBase x)=some v ↔ (x.1 → v=x.2) ∧ (¬x.1 → v=0) := by simp [notInBase];grind
structure Offset where
 expenseAllowableBefore163j : Nat
 apportionedUnder25101or25110 : Bool
 formulaInterest : Nat
 otherInterest : Nat
 nonformulaDividends : Nat
 amountCoveredBy24402or24411 : Nat
 deriving Repr,FromJson,ToJson
def balance (x : Offset) := x.otherInterest+(x.nonformulaDividends-x.amountCoveredBy24402or24411)
def offsets (x : Offset) : Option (Nat × Nat) :=
 if !x.apportionedUnder25101or25110 then some (x.expenseAllowableBefore163j,0)
 else if x.amountCoveredBy24402or24411>x.nonformulaDividends then none
 else
  let covered:=min (x.expenseAllowableBefore163j-x.formulaInterest) (balance x)
  some (x.expenseAllowableBefore163j-covered,covered)
theorem apply_to_nonformula (x : Offset) (v : Nat × Nat) :
 offsets x=some v ↔ v.1+v.2=x.expenseAllowableBefore163j ∧
 (if x.apportionedUnder25101or25110 then x.amountCoveredBy24402or24411≤x.nonformulaDividends ∧
 (v.1=min x.expenseAllowableBefore163j x.formulaInterest+
 (x.expenseAllowableBefore163j-x.formulaInterest-balance x)) else v.2=0) := by
 rcases v with ⟨a,b⟩;simp [offsets];grind
-- Offset where §24411 applies, before limitation to available
-- dividends. The election and historical related-interest rules
-- must already have been applied.
def foreignOffset (x : Nat × Nat × Nat) :=
 (x.2.1*(if x.1<1997 then 10000 else x.2.2),10000)
theorem matched_percentage (x : Nat × Nat × Nat) (v : Nat × Nat) :
 some (foreignOffset x)=some v ↔ v.2=10000 ∧
 (if 1997≤x.1 then v.1=x.2.1*x.2.2 else v.1=x.2.1*10000) := by
 rcases v with ⟨a,b⟩;simp [foreignOffset];grind
-- Timing of the 1989 amendment only. This does not impose
-- the present §163(j) in California.
def timing7210 (x : Nat × Bool × Nat) :=
 x.1>19890710 && !(x.2.1 && x.2.2<19890901)
theorem demand_loans (x : Nat × Bool × Nat) (v : Bool) :
 some (timing7210 x)=some v ↔
 (v ↔ x.1>19890710 ∧ (x.2.1 → x.2.2≥19890901)) := by
 simp [timing7210,ExclusionLaw.sameAnswer v];grind
end TaxLaw.BondLaw
