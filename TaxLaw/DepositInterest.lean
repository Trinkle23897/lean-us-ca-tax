import TaxLaw.ConduitFinancing
namespace TaxLaw.BondLaw
open Lean
structure Institution where
 acceptsDepositsFromPublicInOrdinaryCourse : Bool
 stateOrFederalFinancialSupervision : Bool
 corporation585a2 : Bool
 deriving Repr,FromJson,ToJson
def financial (x : Institution) :=
 (x.acceptsDepositsFromPublicInOrdinaryCourse && x.stateOrFederalFinancialSupervision) || x.corporation585a2
theorem supervisory_rule (x : Institution) (v : Bool) :
 some (financial x)=some v ↔ (v ↔ x.corporation585a2 ∨
 x.stateOrFederalFinancialSupervision ∧ x.acceptsDepositsFromPublicInOrdinaryCourse) := by
 simp [financial,ExclusionLaw.sameAnswer v];grind
-- All amounts in a common unit, including average bases.
-- The two sections have different definitions of deductible
-- interest. The base for §291 does NOT disregard §264.
structure CarryingExpense where
 otherInterest : Nat
 depositsCertificatesAndSharesNotCounted : Nat
 alreadyDisallowed265a : Nat
 furtherDisallowed264 : Nat
 deriving Repr,FromJson,ToJson
def addingInterest (x : CarryingExpense) :=
 let all:=x.otherInterest+x.depositsCertificatesAndSharesNotCounted
 let n:=all-x.alreadyDisallowed265a
 if x.alreadyDisallowed265a+x.furtherDisallowed264>all then none else some (n,n-x.furtherDisallowed264)
theorem before_capitalization (x : CarryingExpense) (v : Nat × Nat) :
 addingInterest x=some v ↔ v.2+x.furtherDisallowed264=v.1 ∧
 v.1+x.alreadyDisallowed265a=x.otherInterest+x.depositsCertificatesAndSharesNotCounted := by
 rcases v with ⟨a,b⟩;simp [addingInterest];grind
structure BankBasis where
 all265 : Nat
 ordinaryAfter : Nat
 specialAfter : Nat
 all291 : Nat
 earlierOrQualified291 : Nat
 deriving Repr,FromJson,ToJson
-- Numerators in fiftieths of the basis unit. Section 265's
-- limited exclusion moves to the §291 window, not to a third pile.
def shifted (s : BankBasis) := min s.all265 (50*s.specialAfter)
def basisSplit (s : BankBasis) :=
 (50*(s.ordinaryAfter+s.specialAfter)-shifted s,50*s.earlierOrQualified291+shifted s)
theorem two_percent (s : BankBasis) (v : Nat × Nat) :
 some (basisSplit s)=some v ↔
 (v.1+v.2=50*(s.ordinaryAfter+s.specialAfter+s.earlierOrQualified291)) ∧
 (if 100*s.specialAfter≤2*s.all265 then v.1=50*s.ordinaryAfter
  else v.2=50*s.earlierOrQualified291+s.all265) := by
 rcases v with ⟨a,b⟩;simp [basisSplit,shifted];split <;>omega
structure Funding where
 institution : Institution
 bank585WithinCorporate291 : Bool
 average : BankBasis
 expense : CarryingExpense
 otherAllocationEstablishedUnderRules : Option Nat
 deriving Repr,FromJson,ToJson
structure Fractions where
 denied265 : Nat × Nat
 denied291 : Nat × Nat
 deriving Repr,DecidableEq,FromJson,ToJson
def goodBasis (x : Funding) :=
 let b:=x.average
 b.all265>0 && b.ordinaryAfter+b.specialAfter≤b.all265 &&
 (!x.bank585WithinCorporate291 || (x.institution.corporation585a2 &&
  b.all291>0 && (basisSplit b).2≤50*b.all291))
def reductions (x : Funding) (c : Nat × Nat) : Fractions :=
 let b:=x.average
 let one:= if !financial x.institution then (0,1) else (c.1*(basisSplit b).1,50*b.all265)
 let two:= if !x.bank585WithinCorporate291 then (0,1)
   else match x.otherAllocationEstablishedUnderRules with
   | some n=>(n,5)
   | none=>(c.2*(basisSplit b).2,250*b.all291)
 ⟨one,two⟩
def bankExpense (x : Funding) : Option Fractions :=
 (addingInterest x.expense).bind fun c=>
 if goodBasis x && x.otherAllocationEstablishedUnderRules.getD 0≤c.2 then some (reductions x c) else none
theorem different_rates (x : Funding) (v : Fractions) :
 bankExpense x=some v ↔ ∃ c, addingInterest x.expense=some c ∧ goodBasis x ∧
 (∀ n, x.otherAllocationEstablishedUnderRules=some n→n≤c.2) ∧
 v.denied265=(if financial x.institution then (c.1*(basisSplit x.average).1,50*x.average.all265) else (0,1)) ∧
 (if x.bank585WithinCorporate291 then
  match x.otherAllocationEstablishedUnderRules with
  | some n=>v.denied291=(n,5)
  | none=>v.denied291=(c.2*(basisSplit x.average).2,250*x.average.all291)
 else v.denied291=(0,1)) := by
 cases v
 cases h:addingInterest x.expense <;> cases a:x.otherAllocationEstablishedUnderRules <;>
    simp [bankExpense,h,a,reductions] <;>grind
def portfolio : Funding :=
 ⟨⟨true,true,true⟩,true,⟨1000000,70000,28000,1000000,22000⟩,⟨35000,15000,0,0⟩,none⟩
end TaxLaw.BondLaw
