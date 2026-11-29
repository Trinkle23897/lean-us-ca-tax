import TaxLaw.LaterBorrowing
namespace TaxLaw.BarrierLaw
open Lean
open Passive
inductive Kind465
 | movie | farm | lease1245 | oilAndGas | geothermal | other
 deriving Repr,DecidableEq,ToJson,FromJson
structure Pair where
 sameKind : Kind465
 tradeOrIncomePurpose : Bool
 samePassThrough : Bool
 serviceYears : Nat × Nat
 validAggregationElection : Bool
 oneBusiness : Bool
 activeManagement : Bool
 managerLossBP : Nat
 specialByRegulation : Option Bool
 groupingFactsConfirmed : Bool
 deriving Repr,FromJson,ToJson
-- Two *different* items in one category. None means this pair
-- lacks a resolved §465 grouping analysis, not separate losses.
def merged (x : Pair) : Option Bool :=
 let sameYear:=sameLeaseGroup x.samePassThrough (x.sameKind==.lease1245)
   x.serviceYears.1 x.serviceYears.2
 let may:=x.samePassThrough && x.validAggregationElection &&
    (x.sameKind != .lease1245 && x.sameKind != .other)
 if x.groupingFactsConfirmed && x.tradeOrIncomePurpose && x.managerLossBP≤10000 then
   some (sameYear || may || group465 x.oneBusiness x.activeManagement
                                       x.samePassThrough x.managerLossBP x.specialByRegulation)
 else none
def Joined (x : Pair) :=
 (x.samePassThrough ∧ ((x.sameKind=.lease1245 ∧ x.serviceYears.1=x.serviceYears.2) ∨
  (x.validAggregationElection ∧ x.sameKind∈[.movie,.farm,.oilAndGas,.geothermal]))) ∨
 x.specialByRegulation=some true ∨ (x.specialByRegulation=none ∧ x.oneBusiness ∧
    (x.activeManagement ∨ x.samePassThrough ∧ x.managerLossBP≥6500))
theorem must_may_or_split (x : Pair) (v : Bool) :
 merged x=some v ↔ x.groupingFactsConfirmed ∧ x.tradeOrIncomePurpose ∧
   x.managerLossBP≤10000 ∧ (v=true ↔ Joined x) := by
 have e:(x.sameKind≠.lease1245 ∧ x.sameKind≠.other) ↔
      x.sameKind∈[.movie,.farm,.oilAndGas,.geothermal]:=by cases x.sameKind <;>decide
 simp only [merged,Joined,← e]
 cases x.specialByRegulation <;>cases v <;>simp [group465,sameLeaseGroup] <;>grind
def sites (n : Nat) : Pair:=⟨.other,true,true,(2023,2025),false,true,false,n,none,true⟩

-- The offset is a permission within §465(c)(7) only. A
-- separately restricted recipient cannot benefit from it.
structure Members where
 affiliatedIncludible1504 : Bool
 consolidatedFiled : Bool
 consolidatedRequired : Bool
 otherHolding : Bool
 otherService5 : Bool
 exceptionBy469Regulation : Bool
 deriving Repr,ToJson,FromJson
def together (x : Members) :=
 let a:=x.affiliatedIncludible1504 && (x.consolidatedFiled || x.consolidatedRequired)
 (a,a && groupLossShared x.otherHolding x.otherService5,
   x.consolidatedFiled && x.affiliatedIncludible1504 && !x.exceptionBy469Regulation)
theorem offset_exception (x : Members) (v : Bool × Bool × Bool) :
 some (together x)=some v ↔
 (v.1 ↔ x.affiliatedIncludible1504 ∧ (x.consolidatedRequired ∨ x.consolidatedFiled)) ∧
 (v.2.1 ↔ v.1 ∧ ¬x.otherHolding ∧ ¬x.otherService5) ∧
 (v.2.2 ↔ x.affiliatedIncludible1504 ∧ x.consolidatedFiled ∧ ¬x.exceptionBy469Regulation):=by
 rcases v with ⟨a,b,c⟩
 simp [together,groupLossShared];grind
end TaxLaw.BarrierLaw
