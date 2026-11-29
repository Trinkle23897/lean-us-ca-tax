import TaxLaw.SeparateLots
namespace TaxLaw.BondLaw
open Lean
structure Outlay where
 paidOrIncurred : California.Date
 sameLocalityAtIssueAndCommonUser : Bool
 fromOutstandingQualifiedSmallExemptDebt : Bool
 amount : Nat
 casualtyReplacedFairValue : Nat
 requiredByLaterGeneralLawOrRule : Bool
 deductibleResearch41b2AiOrIiUnder174A : Bool
 unforeseeableOrMistake : Bool
 deriving Repr,FromJson,ToJson
structure Snapshot where
 issued : California.Date
 testOn : California.Date
 deriving Repr,FromJson,ToJson
-- Amounts net of particular exclusions, and the portion
-- eligible for the once-per-issue unforeseen-cost allowance.
def counted (s : Snapshot) (x : Outlay) :=
 x.paidOrIncurred.stamp ≤ s.testOn.stamp &&
 (ISO.afterMonths x.paidOrIncurred 36).stamp ≥ s.issued.stamp &&
 x.paidOrIncurred.stamp ≤ (ISO.afterMonths s.issued 36).stamp &&
 x.sameLocalityAtIssueAndCommonUser && !x.fromOutstandingQualifiedSmallExemptDebt &&
 !x.requiredByLaterGeneralLawOrRule && !x.deductibleResearch41b2AiOrIiUnder174A
def capital (q : Snapshot × Outlay) :=
 let x:=q.2
 let a:=if counted q.1 x then x.amount-x.casualtyReplacedFairValue else 0
 (a,if x.unforeseeableOrMistake then a else 0)
theorem only_cost_exceeding_casualty (q : Snapshot × Outlay) (v : Nat × Nat) :
 some (capital q)=some v ↔
 (if counted q.1 q.2 then v.1+min q.2.casualtyReplacedFairValue q.2.amount=q.2.amount else v.1=0) ∧
 v.2=(if q.2.unforeseeableOrMistake then v.1 else 0) := by
 rcases v with ⟨a,b⟩;simp [capital];grind
structure Window where
 atDate : Snapshot
 expenses : List Outlay
 urbanGrantCosts : Nat
 net : Nat
 deriving Repr,FromJson,ToJson
def included (w : Window) :=
 (w.expenses.map fun x=>(capital (w.atDate,x)).1).sum
def surprise (w : Window) :=
 (w.expenses.map fun x=>(capital (w.atDate,x)).2).sum
def dateGrant (w : Window) :=
 w.atDate.issued.year≥2007 || Issue.percentAtLeast 95 w.urbanGrantCosts w.net
def capitalAccount (w : Window) :=
 included w - min 1000000 (surprise w) - (if dateGrant w then 10000000 else 0)
theorem carve_out_once (w : Window) (v : Nat) :
 some (capitalAccount w)=some v ↔
 let d:=min 1000000 (surprise w)+
  (if w.atDate.issued.year≤2006 ∧ ¬Issue.percentAtLeast 95 w.urbanGrantCosts w.net then 0 else 10000000)
 v+min (included w) d=included w := by
 simp [capitalAccount,dateGrant];grind
theorem later_spending_no_retroactivity (w : Window) (a : Outlay) (h : a.paidOrIncurred.stamp>w.atDate.testOn.stamp) :
 capitalAccount {w with expenses:=a::w.expenses}=capitalAccount w := by
 have z:capital (w.atDate,a)=(0,0):=by simp [capital,counted];grind
 simp [capitalAccount,included,surprise,dateGrant,z]
def surpriseCost (price : Nat) : Outlay := ⟨⟨2025,4,4⟩,true,false,price,0,false,false,true⟩
def projectDay (n day : Nat) : Window :=
 ⟨⟨⟨2025,4,1⟩,⟨2025,4,day⟩⟩,[{surpriseCost 10000000 with unforeseeableOrMistake:=false},
    surpriseCost 600000,surpriseCost n],0,10000000⟩
end TaxLaw.BondLaw
