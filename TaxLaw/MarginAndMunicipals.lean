import TaxLaw.PrivateAllocation
namespace TaxLaw.BondLaw
open Lean
structure Traced where
 taxable : Nat
 denied : Nat
 investment : Interest.Limitation
 deriving DecidableEq,Repr,ToJson
def ledger (ca exempt : Bool) (interest paid : Nat) : Traced :=
 let allowedToTest:=paid-deniedCost ca (costAlloc exempt paid)
 let amount:=if exempt then 0 else interest
 ⟨amount,paid-allowedToTest,Interest.applyLimit ⟨amount,0,0,0,0⟩ {} allowedToTest 0⟩
theorem permanent_versus_deferred (ca exempt : Bool) (interest paid : Nat) :
 let z:=ledger ca exempt interest paid
 z.denied=deniedCost ca (costAlloc exempt paid) ∧
 z.denied+z.investment.allowed+z.investment.next=paid ∧
 (if exempt then z.denied=paid ∧ z.taxable=0
  else z.taxable=interest ∧ z.investment.next=paid-interest ∧ z.investment.allowed=min paid interest) := by
 cases exempt <;> simp [ledger,tracing_before_limit,Interest.applyLimit,Interest.limitNII,
   Interest.capital,Interest.Election.total];omega

def onSide (ca : Bool) (x : PrivateCase) (b : Alt.Bond) :=
 ledger ca (if ca then b.caOrLocalCA else Alt.exempt103 b) x.interest x.borrowingCost
def inputMargin (x : PrivateCase) (b : Alt.Bond) : Personal.Input :=
 let u:=(onSide false x b).taxable
 let c:=(onSide true x b).taxable
 let base:=Loss.simpleReturn {Loss.zero with wagesOneEarner:=x.wage} 0 0 0 0
 let h:={base.base.household with taxableInterest:=u,taxExemptInterest:=x.interest-u}
 let s:={base.base.california with adjustments:={otherStateMunicipalInterest:=c-u,otherSubtractions:=u-c}}
 let first:={base.base with household:=h,california:=s,federalItemize:=none,californiaItemize:=none}
 {base with base:=first,otherFederalAMTI:=Alt.preference57 b}
-- No §57 interest with margin in this constrained return.
-- Otherwise AMT Form 4952 needs a separate reconstruction.
def amendedBooks (x : PrivateCase) (b : Alt.Bond) (p : Personal.Prepared) :=
 let u:=(onSide false x b).investment
 let c:=(onSide true x b).investment
 let accounts:Interest.Sides _:=⟨u,u,c,c⟩
 {p with state:={p.state with items:=Interest.stateItems p.state.items accounts},
         events:={p.events with investmentLoan?:=some accounts}}
structure HolderReturn where
 population : Nat
 qualifiesInClass : Bool
 privateAndQualified : Bool
 usesFromThirdSecondFirstAndCurrent : Nat × Nat × Nat × Nat
 passesCap : Bool
 general147 : Bool
 federalPreference : Nat
 us : Traced
 state : Traced
 owner : Personal.Output
 deriving Repr,ToJson
def finalStatement (x : PrivateCase) (p : Nat) (q : Bool) (t : Personal.Output) : HolderReturn :=
 let b:=initialDebt x p q
 let split:=if fourths (volumeClass x)=0 then (0,0,0,0) else consumed (issuerDebts x)
 ⟨p,q,Alt.privateQualified b,split,consumes (volumeInfo x p,volumeClass x),tests (assessAll x),
   Alt.preference57 b,onSide false x b,onSide true x b,t⟩
def ready (x : PrivateCase) (p : Nat) (q : Bool) :=
 withinRequest x p &&
 (x.borrowingCost==0 || (Alt.preference57 (initialDebt x p q)==0 && x.wage+x.interest≤200000))
def privateIncome (x : PrivateCase) : Except String HolderReturn := do
 let some e:=totals2025 x.state | throw "No ordinary 2025 ceiling for this location"
 let some q:=x.file.decision | throw "Review the affected area and program"
 if !ready x e.1 q then
   throw "Check sole issue, asset uses, issuer approvals, investment portfolio, NIIT and AMT interest"
 let b:=initialDebt x e.1 q
 let input:=inputMargin x b
 let s ← Personal.prepare input
 let books:=amendedBooks x b s
 let r:=Personal.compute input books
 let _ ← Personal.checkOutput input books r
 return finalStatement x e.1 q r
end TaxLaw.BondLaw
