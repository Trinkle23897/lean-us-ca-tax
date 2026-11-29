import TaxLaw.QualifiedGrant
namespace TaxLaw.ReceiptsLaw
open Lean
open California
-- Exercise or settlement after 2017. One eligible same-kind
-- group in the grant year, with any aggregation resolved. Do not
-- rely on a different kind of grant to qualify this employee.
structure EquityFacts where
 group : Employer
 worker : Worker
 lastCalendarYear : Buyback
 employerStockGrantedForServices : Bool
 exerciseOrRSUSettlementAfter2017 : Bool
 saleBackOrCashAtFirstTrigger : Bool
 notice2018WithholdingSecured : Bool
 beforeElectionTradable : Bool
 elected83b : Bool
 prescribedFiling : Bool
 trigger : Date
 filed : Date
 holidays : List Date
 deriving Repr,ToJson,FromJson
def sectionI (x : EquityFacts) : Option (Bool × Bool) := do
 let g ← groupEligible x.group
 let b ← repurchases x.lastCalendarYear
 if !x.trigger.valid || !x.filed.valid || x.group.year>x.trigger.year || x.filed.stamp<x.trigger.stamp ||
    !x.holidays.all Date.valid then none else
 let involved := g && (employeeStatus x.worker).2 && x.employerStockGrantedForServices &&
        x.exerciseOrRSUSettlementAfter2017 && !x.saleBackOrCashAtFirstTrigger
 return (involved,involved && x.notice2018WithholdingSecured && !x.beforeElectionTradable &&
     !x.elected83b && b.1 && x.prescribedFiling && ISO.timely83b x.trigger x.filed x.holidays)
-- 'involved' engages (i)(6)'s duty on the issuing corporation,
-- independent of whether the election is timely and effective.
def Filed83 (x : EquityFacts) (g : Bool) (b : Bool × Option Nat) (v : Bool × Bool) : Prop :=
  x.trigger.valid ∧ x.filed.valid ∧ x.group.year≤x.trigger.year ∧
  x.filed.stamp≥x.trigger.stamp ∧ x.holidays.all Date.valid ∧
  (v.1 = true ↔ g ∧ (employeeStatus x.worker).2 ∧ x.employerStockGrantedForServices ∧
     x.exerciseOrRSUSettlementAfter2017 ∧ ¬x.saleBackOrCashAtFirstTrigger) ∧
  (v.2 = true ↔ v.1 ∧ x.notice2018WithholdingSecured ∧ x.prescribedFiling ∧ b.1 ∧
     ISO.timely83b x.trigger x.filed x.holidays ∧ ¬x.beforeElectionTradable ∧ ¬x.elected83b)
def Chosen83 (x : EquityFacts) (v : Bool × Bool) : Prop :=
 ∃ g b, Grants x.group g ∧ Repurchased x.lastCalendarYear b ∧ Filed83 x g b v
theorem all_conditions (x : EquityFacts) (v : Bool × Bool) :
 sectionI x = some v ↔ Chosen83 x v := by
 simp only [Chosen83,←never_pool_kinds,←quarter_or_all]
 unfold sectionI
 cases groupEligible x.group <;> cases repurchases x.lastCalendarYear <;>
   cases v <;> simp [Filed83] <;> grind
-- Include market tradability only on an established market
-- recognized under a separate provision. No adverse event omitted
-- through the observation date. Zero dates are never sentinels.
structure Frozen where
 whenChosen : EquityFacts
 valueAtTrigger : Nat
 pricePaid : Nat
 firstTransferableIncludingToEmployer : Option Date
 firstExcluded : Option Date
 publicTrading : Option Date
 validRevocation : Option Date
 asOf : Date
 deriving Repr,ToJson,FromJson
def events (f : Frozen) :=
  [f.firstTransferableIncludingToEmployer,f.firstExcluded,f.publicTrading,f.validRevocation].filterMap id
def fifth (f : Frozen) := ISO.afterMonths f.whenChosen.trigger 60
def first (f : Frozen) := ((events f).map Date.stamp).foldl min (fifth f).stamp
theorem first_of_five (f : Frozen) (n : Nat) :
 first f = n ↔ (n=(fifth f).stamp ∨ n ∈ (events f).map Date.stamp) ∧
  n≤(fifth f).stamp ∧ ∀ d ∈ events f, n≤d.stamp := by
 have p (xs : List Date) (a : Nat) :
   (xs.map Date.stamp).foldl min a = n ↔
   (n=a ∨ n ∈ xs.map Date.stamp) ∧ n≤a ∧ ∀ d ∈ xs, n≤d.stamp := by
  induction xs generalizing a with
  | nil => simp;omega
  | cons d ds ih =>
    simp only [List.map_cons,List.foldl_cons,ih,List.mem_cons]
    grind
 exact p _ _

def recordGrant : EquityFacts :=
 ⟨startup 80,waged 11,purchase 0,true,true,false,true,false,false,true,
   ⟨2024,6,3⟩,⟨2024,7,3⟩,[]⟩
end TaxLaw.ReceiptsLaw
