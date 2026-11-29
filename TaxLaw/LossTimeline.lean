import TaxLaw.ElectingEarlierYears
namespace TaxLaw.CarryLaw
open Lean
open Loss
-- Apply §172(b)(2) in order. Missing even the first required
-- year cannot silently become unused carryover.
def toYears (e : CarryElection) (bal : Nat) : List Target → Option (List UseBack)
 | []=>some []
 | t::ts=>do
    let v←intoYear ⟨e,bal,t⟩
    let vs←toYears e (bal-v.amount) ts
    return v::vs
def InOrder (e : CarryElection) (p : Opening) (bal : Nat) : List Target → List UseBack → Prop
 | [],[]=>True
 | t::ts,v::vs=> AppliedBack ⟨e,bal,t⟩ p v ∧ InOrder e p (bal-v.amount) ts vs
 | _,_=>False
theorem chronological (e : CarryElection) (p : Opening) (found : opening e=some p)
  (bal : Nat) (ts : List Target) (vs : List UseBack) :
 toYears e bal ts=some vs ↔ InOrder e p bal ts vs := by
 induction ts generalizing bal vs with
 | nil=>cases vs <;>simp [toYears,InOrder]
 | cons t ts ih=>
   have first (v : UseBack) : intoYear ⟨e,bal,t⟩=some v ↔ AppliedBack ⟨e,bal,t⟩ p v:=by
     simp [receiving_year,found]
   cases vs <;>simp [toYears,InOrder,Option.bind_eq_some_iff,first,ih]
theorem capped_earlier (e : CarryElection) (p : Opening) (bal : Nat)
   (ts : List Target) (vs : List UseBack) (ord : InOrder e p bal ts vs) :
 (vs.map UseBack.amount).sum≤bal := by
 induction ts generalizing bal vs with
 | nil=>cases vs <;>simp [InOrder] at *
 | cons t ts ih=>
   cases vs with
   | nil=>contradiction
   | cons v vs=>
     have tail:=ih _ _ ord.2
     have first: v.amount≤bal:=by
       rcases ord.1 with ⟨_,h⟩|⟨_,_,h,_⟩ <;>simp [h]
       exact Nat.min_le_left _ _
     simpa using (show v.amount+(vs.map UseBack.amount).sum≤bal by omega)

structure BackFile where
 loss : CarryElection
 targets : List Target
 deriving Repr,ToJson,FromJson
def datesOK (x : BackFile) (p : Opening) :=
 x.targets.map Target.receivingYear==List.range' (x.loss.year-p.back.years) p.back.years &&
 (p.back.years !=5 || x.loss.includes965==x.targets.any Target.section965aAmount)
def taken (x : BackFile) : Option (List UseBack) := do
 let p←opening x.loss
 if !datesOK x p then none else toYears x.loss (p.back.farm+p.back.regular) x.targets
theorem all_needed_years (x : BackFile) (v : List UseBack) :
 taken x=some v ↔ ∃ p, opening x.loss=some p ∧ datesOK x p ∧
          InOrder x.loss p (p.back.farm+p.back.regular) x.targets v := by
 cases e:opening x.loss with
 | none=>simp [taken,e]
 | some p=>
   by_cases d:datesOK x p=true <;>simp [taken,e,d,chronological _ _ e]
-- Same-year farm and nonfarm tranches after carrybacks. Modify
-- income before this and any subsequent vintage, §172(b)(2).
structure TwoBalances where
 farm : Nat
 nonfarm : Nat
 modifiedForwardCapacity : Nat
 deriving Repr,ToJson,FromJson
def byKind (x : TwoBalances) :=
 let ordinary:=min x.nonfarm x.modifiedForwardCapacity
 (ordinary,min x.farm (x.modifiedForwardCapacity-ordinary))
theorem farm_after_trade (x : TwoBalances) (v : Nat × Nat) :
 some (byKind x)=some v ↔ v.1≤x.nonfarm ∧ v.2≤x.farm ∧
 v.1+v.2=min (x.farm+x.nonfarm) x.modifiedForwardCapacity ∧
 (v.2>0 → v.1=x.nonfarm) := by
 cases v;simp only [byKind,Option.some.injEq,Prod.mk.injEq];omega
def olderFarmer : BackFile :=
 ⟨farmer,[⟨2023,true,false,false,false,26000⟩,⟨2024,true,false,false,false,30000⟩]⟩
def forwardYear (x : Nat × Bool) := oldLimit x.1 x.2
theorem forward_limit (x : Nat × Bool) (v : Option Nat) :
 some (forwardYear x)=some v ↔
 ((x.1<2018 ∨ x.2) ∧ v=some (x.1+20)) ∨ (2018≤x.1 ∧ ¬x.2 ∧ v=none) := by
 unfold forwardYear oldLimit;grind
end TaxLaw.CarryLaw
