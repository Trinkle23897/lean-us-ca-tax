import TaxLaw.AcquirerAndTransferorYear
import TaxLaw.CorporateSubchapterAndLoss

namespace TaxLaw.CorporateEarningsLaw
open Lean
open California (Date)

def firstOfEndingYears (d : Date) (years : Nat) : Date :=
  let anniversary := Date.mk (d.year-years) d.month d.day
  California.Statute.plusDays 1 (if anniversary.valid then anniversary else ⟨d.year-years,2,28⟩)
def latestDay (a b : Date) := if a.stamp ≥ b.stamp then a else b
def earliestDay (a b : Date) := if a.stamp ≤ b.stamp then a else b

structure TestingWindow where
  day : Date
  changeYearStart : Date
  firstLossOrCreditYearStart : Option Date := none
  provenFirstBuiltInLossYear : Option Date := none
  previousChange : Option Date := none
  deriving Repr, FromJson, ToJson
def startOfTesting (x : TestingWindow) (netUnrealizedLoss : Bool) : Date :=
  let ordinary := firstOfEndingYears x.day 3
  let a := earliestDay x.changeYearStart (x.firstLossOrCreditYearStart.getD x.changeYearStart)
  let b := if netUnrealizedLoss then earliestDay a (x.provenFirstBuiltInLossYear.getD ordinary) else a
  let previous := (x.previousChange.map (California.Statute.plusDays 1)).getD ordinary
  latestDay ordinary (latestDay b previous)
def validTestingWindow (x : TestingWindow) :=
  x.day.valid2025 && EnterpriseLaw.annualPeriod ⟨x.changeYearStart,x.day⟩ &&
    x.firstLossOrCreditYearStart.all (fun d => d.valid && d.stamp ≤ x.day.stamp) &&
    x.provenFirstBuiltInLossYear.all (fun d => d.valid && d.stamp ≤ x.day.stamp) &&
    x.previousChange.all (fun d => d.valid && d.stamp < x.day.stamp)

inductive ContinuingHolder where
  | ordinary | inheritance | giftOrTrust | interspousal | pecuniary | separation
  deriving Repr, FromJson, ToJson, DecidableEq
structure WorthlessRetained where
  holderYearCloses : Date
  highestOwnerValueInThreeYears : Nat
  worthlessAndRetainedAtClose : Bool
  deriving Repr, FromJson, ToJson
def resetsHolder (x : WorthlessRetained) (d : Date) :=
  x.worthlessAndRetainedAtClose && x.highestOwnerValueInThreeYears ≥ 500000 &&
    x.holderYearCloses.stamp < d.stamp

-- Exact millionths of stock value. Divide each holder into lots with
-- a common history. A tacked lot uses the transferee's identity even
-- at earlier observations. Each small-holder lot designates its
-- public group after regulatory segregation and pro rata allocation.
structure StockHistory where
  personAfterFamilyAndEntityAttribution : Option Nat
  publicGroup : Nat
  millionthsAtDates : List Nat
  tacksAs : ContinuingHolder := .ordinary
  worthless : Option WorthlessRetained := none
  deriving Repr, FromJson, ToJson
structure OwnershipTest where
  window : TestingWindow
  -- Opening snapshot, every relevant change and the tested snapshot.
  dates : List Date
  ownership : List StockHistory
  qualifyingReorganization : Option Reorg.Kind := none
  distributionMeets354b1 : Bool := false
  otherRegulatedEquityShift : Bool := false
  solelyRelativeClassValueFluctuationsDisregarded : Bool := false
  completeHistoryAndAttributionIncluding382OptionsConfirmed : Bool
  deriving Repr, FromJson, ToJson

def heldAtIndex (x : OwnershipTest) (a : StockHistory) (i : Nat) :=
  let whenHeld := (x.dates[i]?).getD x.window.day
  if a.worthless.any (fun w => resetsHolder w x.window.day && whenHeld.stamp ≤ w.holderYearCloses.stamp)
    then 0 else (a.millionthsAtDates[i]?).getD 0
def validHistory (x : OwnershipTest) (netLoss : Bool) :=
  x.completeHistoryAndAttributionIncluding382OptionsConfirmed && validTestingWindow x.window &&
    x.dates.length ≥ 2 && x.dates.head? == some (startOfTesting x.window netLoss) &&
    x.dates.getLast? == some x.window.day && x.dates.all (·.valid) &&
    x.dates.Pairwise (fun a b => a.stamp ≤ b.stamp) &&
    x.ownership.all (fun a => a.millionthsAtDates.length == x.dates.length &&
      a.worthless.all (fun w => w.holderYearCloses.valid && w.highestOwnerValueInThreeYears ≤ 1000000)) &&
    (List.range x.dates.length).all (fun i =>
      (x.ownership.map (fun a => (a.millionthsAtDates[i]?).getD 0)).sum == 1000000)
def amountsAtDates (x : OwnershipTest) (lots : List StockHistory) :=
  (List.range x.dates.length).map fun i => (lots.map (heldAtIndex x · i)).sum
def trackedHolder (x : OwnershipTest) (lot : StockHistory) :=
  let person := lot.personAfterFamilyAndEntityAttribution
  let direct := x.ownership.filter (·.personAfterFamilyAndEntityAttribution == person)
  if person.isSome && (amountsAtDates x direct).any (· ≥ 50000)
    then 2*(person.getD 0) else 2*lot.publicGroup+1
def trackingGroups (x : OwnershipTest) : List (Nat × List Nat) :=
  let tagged := x.ownership.map (fun a => (trackedHolder x a,a))
  let ids := (tagged.map Prod.fst).eraseDups
  ids.map fun n => (n,amountsAtDates x ((tagged.filter (·.1 == n)).map Prod.snd))
def shiftsAtTest (x : OwnershipTest) : List Reorg.Shift :=
  (trackingGroups x).map fun (key,positions) =>
    ⟨key,positions.foldl min 1000000,positions.getLast?.getD 0⟩
def hasOwnerShift (x : OwnershipTest) :=
  !x.solelyRelativeClassValueFluctuationsDisregarded &&
    (trackingGroups x).any (fun (_,s) => s.getLast? != s[s.length-2]?)
def hasEquityShift (x : OwnershipTest) :=
  x.otherRegulatedEquityShift || x.qualifyingReorganization.any (fun k =>
    k != .changeF && ((k != .controlledD && k != .courtG) || x.distributionMeets354b1))
def ownershipMoved (x : OwnershipTest) :=
  (hasOwnerShift x || hasEquityShift x) && Reorg.change (shiftsAtTest x)

def midyearStockWindow : TestingWindow :=
  ⟨⟨2025,6,30⟩,⟨2025,1,1⟩,some ⟨2017,1,1⟩,none,none⟩
def stockChangeExample (buys : Nat) : OwnershipTest :=
  {window := midyearStockWindow, dates := [⟨2022,7,1⟩,⟨2025,6,30⟩],
   ownership := [⟨some 1,0,[1000000,1000000-buys],.ordinary,none⟩,
                 ⟨some 2,0,[0,buys],.ordinary,none⟩],
   completeHistoryAndAttributionIncluding382OptionsConfirmed := true}
theorem three_year_restart :
    let w := {midyearStockWindow with firstLossOrCreditYearStart := none}
    startOfTesting w false = ⟨2025,1,1⟩ ∧ startOfTesting w true = ⟨2022,7,1⟩ ∧
    startOfTesting {w with provenFirstBuiltInLossYear := some ⟨2024,1,1⟩} true = ⟨2024,1,1⟩ ∧
    startOfTesting {w with previousChange := some ⟨2024,2,28⟩} true = ⟨2024,2,29⟩ :=
  by decide +kernel
theorem one_millionth_tips_change :
    validHistory (stockChangeExample 500001) false ∧
    ¬ownershipMoved (stockChangeExample 500000) ∧ ownershipMoved (stockChangeExample 500001) :=
  by decide +kernel
def smallHolders (separate : Bool) : OwnershipTest :=
  {stockChangeExample 0 with ownership :=
    [⟨some 1,0,[960000,960000],.ordinary,none⟩,
     ⟨some 2,0,[40000,0],.ordinary,none⟩,⟨some 3,if separate then 1 else 0,[0,40000],.ordinary,none⟩]}
theorem pool_before_measuring_low :
    Reorg.increases (shiftsAtTest (smallHolders false)) = 0 ∧
    Reorg.increases (shiftsAtTest (smallHolders true)) = 40000 := by decide +kernel
end TaxLaw.CorporateEarningsLaw
