import TaxLaw.AnnualBook
namespace TaxLaw.OrdinaryBase
open Lean
open Definitions Personal
structure LedgerTax where
  federal : Account
  state : Account
  owner : Output
  deriving Repr,ToJson

def jointBooks (b : Book) : Except String LedgerTax := do
  if !b.categoryAndSignRecipientAndIndividualAmountsReviewed ||
    !b.fullIncomeAndUniqueAggregatedCostUnits || b.taxpayer.base.california.residence.source?.isSome then
    throw "Verify both full-year ledgers, signs, beneficiaries, unique keys, allocation and tax character."
  let some u := account false b | throw "Incomplete federal income, exclusion or expenditure"
  let some c := account true b | throw "Incomplete state income, exclusion or expenditure"
  let t ← Personal.calculate b.taxpayer
  if !agreesWithReturn b u.gross || u.adjustedGross != t.federal.line.agi ||
      c.adjustedGross != t.california.worldAGI then
    throw "Statutory books and the individual income schedules disagree."
  return ⟨u,c,t⟩

theorem independent_agi (b : Book) (a : LedgerTax) (ok : jointBooks b = .ok a) :
    account false b = some a.federal ∧ account true b = some a.state ∧
    Personal.calculate b.taxpayer = .ok a.owner ∧
    a.federal.adjustedGross = a.owner.federal.line.agi ∧
    a.state.adjustedGross = a.owner.california.worldAGI ∧
    a.state.adjustedGross - a.federal.adjustedGross =
      (a.state.gross:Int)-a.federal.gross+a.federal.aboveLine-a.state.aboveLine := by
  simp only [jointBooks] at ok
  split at ok <;> try contradiction
  cases u : account false b <;> simp only [u] at ok <;> try contradiction
  cases c : account true b <;> simp only [c] at ok <;> try contradiction
  cases t : Personal.calculate b.taxpayer <;>
    simp only [Bind.bind,Except.bind,t] at ok <;> try contradiction
  split at ok <;> try contradiction
  rw [←Except.ok.inj ok]
  have v := (account_verified false b _ u).2.1
  have w := (account_verified true b _ c).2.1
  refine ⟨rfl,rfl,rfl,?_,?_,?_⟩ <;> dsimp only <;> grind

def revenue (n : Nat) (k : Source) (amt u s : Nat) : Portion :=
  ⟨n,k,amt,some true,some u,some s⟩

def booksExample (fromOtherState : Bool) : Book :=
  let outOfState := if fromOtherState then 5000 else 0
  let h := {California.Examples.worker with
    educatorExpenses := 300,hsaContributions := 4000,taxableInterest := 2000,taxExemptInterest := 5000}
  let b := Cases.baseline.base
  let c := {b.california with
    adjustments := {treasuryInterest := 2000, otherStateMunicipalInterest := outOfState}}
  let x := {Cases.baseline with base := {b with household := h,california := c}}
  ⟨x, [revenue 1 .compensation 100000 0 0,revenue 2 .interest 2000 0 2000,
       revenue 3 .interest 5000 5000 (5000-outOfState)],
      [⟨⟨1,.hsa223,4000⟩,4000⟩,⟨⟨2,.classroom (faculty 900 400),400⟩,400⟩],true,true⟩
end TaxLaw.OrdinaryBase
