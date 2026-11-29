import TaxLaw.FounderReturn

namespace TaxLaw.Reorg
open SourceReading Lean
open California (Date)

structure Purchased where
  day : Date
  acquiredVoteBP : Nat
  acquiredValueBP : Nat
  actualPurchaseWithin338h3 : Bool
  deriving Repr, FromJson, ToJson

def inWindow (throughDate : Date) (p : Purchased) :=
  p.actualPurchaseWithin338h3 && p.day.stamp ≤ throughDate.stamp &&
    throughDate.stamp < (ISO.afterMonths p.day 12).stamp

def interests (xs : List Purchased) : DRD.Stake :=
  ⟨(xs.map Purchased.acquiredVoteBP).sum,(xs.map Purchased.acquiredValueBP).sum⟩

def obtains (xs : List Purchased) (p : Purchased) :=
  p.actualPurchaseWithin338h3 && DRD.held (interests (xs.filter (inWindow p.day))) 8000

/-- Identify the earliest day in any qualifying purchase window.
    Fixed fractions throughout, no sales, no gain recognition
    election and no §1504(a)(4) stock. -/
def first (xs : List Purchased) :=
  (xs.filter (obtains xs)).foldl (fun (previous : Option Date) p =>
    if previous.any (fun d => d.stamp ≤ p.day.stamp) then previous else some p.day) none

def sameState (stamp : Nat) (bindingBeforeAndThroughout : Bool) :=
  stamp ≥ 20190701 && !bindingBeforeAndThroughout

def localElection : Article "CA:24451.1" :=
  ⟨direct (fun x : Nat × Bool × Bool => sameState x.1 x.2.1) (fun x => x.2.2)⟩

def deadline (day : Date) := ISO.afterMonths {day with day := 15} 9

structure Deal where
  corporationBuysCorporateTarget : Bool
  lots : List Purchased
  filed8023 : Option Date
  validOrdinaryOrPermittedJointElection : Bool
  /-- Conclusion of Reg. 1.338-8, not the printed automatic-election
      language of §338(e). Does not elect for the target. -/
  regulatedCarryoverForSeparateAsset : Bool
  earlierContinuingBindingContract : Bool
  closed : List Date
  preexistingValueBP : Nat
  adjustedRecentCost : Nat
  nonrecentCost : Nat
  estimatedLiabilitiesAndAdjustment : Int
  allFactsIncludingBasesAndNoReliefChecked : Bool
  deriving Repr, FromJson, ToJson

def qsp (x : Deal) :=
  if x.corporationBuysCorporateTarget then first x.lots else none

def elect (x : Deal) (day due : Date) :=
  x.validOrdinaryOrPermittedJointElection &&
    x.filed8023.any (fun k => k.stamp ≥ day.stamp && k.stamp ≤ due.stamp)

def grossed (x : Deal) (day : Date) :=
  let prior := x.lots.filter (fun k => k.day.stamp ≤ day.stamp)
  let current := (interests (prior.filter (inWindow day))).valueBP
  let older := x.preexistingValueBP + (interests prior).valueBP - current
  let newCost := DRD.ratio (10000-older) current x.adjustedRecentCost
  newCost+(x.nonrecentCost:Int)+x.estimatedLiabilitiesAndAdjustment

def purchase : Article "US:338" := ⟨direct (fun x => x.allFactsIncludingBasesAndNoReliefChecked)
  (fun x : Deal => (qsp x).map fun d =>
    (d,(Returns.following (deadline d) x.closed).map (fun k =>
      (k,elect x d k,if elect x d k then some (grossed x d) else none))))⟩

theorem asset_not_election (x : Deal) (d stop : Date) :
    elect {x with regulatedCarryoverForSeparateAsset := true} d stop =
    elect {x with regulatedCarryoverForSeparateAsset := false} d stop := rfl

structure Closing where
  acquisitionStamp : Option Nat
  deadlineStamp : Option Nat
  elected : Bool
  californiaBound : Option Bool
  carryoverOnSeparateAsset : Bool
  oldSaleStamp : Option Nat
  newPurchaseStamp : Option Nat
  tentativeAGUB : Option Int
  deriving Repr, ToJson, DecidableEq

def acquire (x : Deal) : Except String Closing := do
  let i := interests x.lots
  if !x.allFactsIncludingBasesAndNoReliefChecked || x.lots.isEmpty || !DRD.validStake i ||
      x.preexistingValueBP+i.valueBP > 10000 || x.filed8023.any (fun d => !d.valid) ||
      !x.closed.all Date.valid ||
      x.lots.any (fun k => !k.day.valid || !(ISO.afterMonths k.day 12).valid || k.day.year > 2025 ||
                        k.acquiredValueBP == 0) then
    throw "Review purchase definition, attribution, percentages, rolling dates and deadlines"
  let some d := qsp x | return ⟨none,none,false,none,false,none,none,none⟩
  if d.year != 2025 then throw "Review earlier acquisition year"
  let some endDay := Returns.following (deadline d) x.closed | throw "Unknown election deadline"
  let made := elect x d endDay
  let basis := grossed x d
  if made && basis < 0 then throw "Review gross-up, liabilities and aggregate basis rules"
  return ⟨some d.stamp,some endDay.stamp,made,if sameState d.stamp x.earlierContinuingBindingContract
    then some made else none,x.regulatedCarryoverForSeparateAsset,
    if made then some d.stamp else none,if made then some (California.Statute.plusDays 1 d).stamp else none,
    if made then some basis else none⟩

def purchases (day : Nat) (whenFiled := 15) : Deal :=
  ⟨true,[⟨⟨2024,10,5⟩,2000,2000,true⟩,⟨⟨2025,10,day⟩,6000,6000,true⟩],
   some ⟨2026,7,whenFiled⟩,true,false,false,[],0,480000,0,120000,true⟩

theorem rolling_year :
    (qsp (purchases 4)).map Date.stamp = some 20251004 ∧ qsp (purchases 5) = none := by decide +kernel

end TaxLaw.Reorg
