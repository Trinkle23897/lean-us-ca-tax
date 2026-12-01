import TaxLaw.StatutoryCheck
import TaxLaw.CheckFederalSpecificLots
import TaxLaw.ReviewFederalOrdering

namespace TaxLaw.CheckFederalStockBasis
open Lean StatutoryCheck

open California (Date)
open CheckFederalEnergyCosts (Money cash cents)
open CheckFederalSecurityAccounts CheckFederalSpecificLots
open CheckFederalSale (Basis)

inductive Event where
  | saleOrExchange (netRealizedCents : Int)
  | moveToAnotherAccount (planStockChargeAdjustment : Int)
  | otherDisposition
  deriving Repr, ToJson, FromJson

structure Disposal where
  day : Date
  security : Security
  poolMemberLot : Nat
  inventory : List Lot
  selection : Selection
  unitsRemoved : Nat
  event : Event
  deriving Repr, ToJson, FromJson

def locate (xs : List Lot) (id : Nat) := xs.find? fun l => l.id == id

def inventory (q : Disposal) (l : Lot) :=
  let p := q.inventory.filter (sharesAccount q.security l)
  ReviewFederal.sortedByKey (fun x => x.acquired.stamp) (ReviewFederal.sortedByKey Lot.timeOrderWithinDay p)

noncomputable def account (q : Disposal) (l : Lot) : List Lot := by
  classical
  let p := q.inventory.filter (fun b => decide (pooled q.security l b))
  exact ReviewFederal.mergeByKey (fun x => x.acquired.stamp) (ReviewFederal.mergeByKey Lot.timeOrderWithinDay p)

theorem within_identical_account (q : Disposal) (a : Lot) : inventory q a = account q a := by
  classical
  have h : sharesAccount q.security a = fun b => decide (pooled q.security a b) := by
    funext b
    have t := accounts_separate_unless_elected q.security a b
    grind
  simp only [inventory,account,ReviewFederal.sorted_by_key_eq,h]

def requested (q : Disposal) (a : Lot) :=
  choose (digital q.security) a.nomineeBroker (averaging q.security a) q.selection q.unitsRemoved

noncomputable def ordered (q : Disposal) (a : Lot) :=
  order (digital q.security) a.nomineeBroker (averaging q.security a) q.selection q.unitsRemoved

def tickets (q : Disposal) (ls : List Lot) (a : Lot) :=
  (requested q a).getD (fifo ls q.unitsRemoved)

noncomputable def usedShares (q : Disposal) (ls : List Lot) (a : Lot) :=
  (ordered q a).getD (cut ls 0 q.unitsRemoved)

theorem oldest_or_designated (q : Disposal) (ls : List Lot) (a : Lot) :
    tickets q ls a = usedShares q ls a := by
  have h := consumes_earliest ls q.unitsRemoved 0
  simpa only [tickets,usedShares,requested,ordered,instructions,Nat.sub_zero] using
    congrArg (fun t => (ordered q a).getD t) h

def valuation (s : Security) (a : Lot) (ls : List Lot) : List Lot :=
  if averaging s a then ls
  else if isStock s && a.aggregateTrade.isSome then
    ls.filter (fun l => l.acquired == a.acquired && a.aggregateTrade == l.aggregateTrade)
  else [a]

def adjustedGift (average : Bool) (a : Lot) : Basis :=
  match a.lossGiftFmvAndWrittenFmvConsent with
  | some (v,true) => if average then ⟨v,v⟩ else a.basisBeforeSale
  | _ => a.basisBeforeSale

def valueBasis (s : Security) (a : Lot) (ls : List Lot) (f : Basis → Nat) :=
  ((valuation s a ls).map (fun l => f (adjustedGift (averaging s a) l))).sum

def count (s : Security) (a : Lot) (ls : List Lot) := ((valuation s a ls).map Lot.units).sum

def applied (n size cost : Nat) := cents cost / cents size * cents n
def weighted (n size cost : Nat) := cents n / cents size * cents cost

theorem fractional_units (n all value : Nat) : applied n all value = weighted n all value := by
  unfold applied weighted
  grind

structure Line where
  lot : Nat
  acquired : Date
  units : Nat
  gainBasis : Money
  lossBasis : Money
  realizedGainOrLoss : Option Money
  deriving Repr, DecidableEq, ToJson

-- Shares disposed at one price. For differently priced executions,
-- report each sale at its own price. Sale amounts are §1001 realized,
-- before wash-sale and recognition provisions.
def charge (e : Event) (n all : Nat) :=
  match e with
  | .moveToAnotherAccount c => (c : Rat)*cents n/cents all
  | _ => 0

def line (price : Nat → Nat → Nat → Rat) (q : Disposal) (ls : List Lot)
    (k : Ticket) (a : Lot) : Line :=
  let cost := fun which => price k.units (count q.security a ls) (valueBasis q.security a ls which)
  let gain := cost Basis.gain
  let loss := cost Basis.loss
  let extra := charge q.event k.units q.unitsRemoved
  let pnl := match q.event with
    | .saleOrExchange amount =>
      let received := (amount : Rat)*cents k.units/cents q.unitsRemoved
      some (cash (max 0 (received-gain)-max 0 (loss-received)))
    | _ => none
  ⟨a.id,a.acquired,k.units,cash (gain+extra),cash (loss+extra),pnl⟩

def backed (ls : List Lot) (t : Ticket) :=
  0 < t.units && (locate ls t.lot).any (fun a => t.units ≤ a.units)

def recordValid (q : Disposal) (a l : Lot) :=
  l.units > 0 && l.acquired.valid && l.acquired.stamp ≤ q.day.stamp &&
    l.basisBeforeSale.loss ≤ l.basisBeforeSale.gain &&
    l.currentPlan.all (fun p => p.dateAcquiredOrEnteredPlan.valid && p.minimumEveryDividendBps ≤ 10000 &&
      p.dateAcquiredOrEnteredPlan.stamp ≤ q.day.stamp) &&
    averaging q.security a == averaging q.security l &&
    (!averaging q.security a || (l.lossGiftFmvAndWrittenFmvConsent.all Prod.snd &&
      (adjustedGift true l).gain == (adjustedGift true l).loss))

def evidence (q : Disposal) (a : Lot) (ts : List Ticket) (ls : List Lot) :=
  q.day.valid && q.day.year == 2025 && q.unitsRemoved > 0 && ls.all (recordValid q a) &&
    decide ((q.inventory.map Lot.id).Nodup) && decide ((ts.map Ticket.lot).Nodup) &&
    (ts.map Ticket.units).sum == q.unitsRemoved && ts.all (backed ls)

structure Calculation where
  costAveragedByElectionOrDefault : Bool
  adequateSpecificIdentification : Bool
  institutionNoticeOutstanding : Bool
  treatedAsCovered : Bool
  usedOrTransferred : List Line
  deriving Repr, DecidableEq, ToJson

def missing := "核对 2025 处置日期、同一证券账户和指定份额。赠与亏损股平均成本须有书面市价选择。"

def bill (price : Nat → Nat → Nat → Rat) (q : Disposal) (a : Lot)
    (ls : List Lot) (ts : List Ticket) (designated : Bool) : Outcome Calculation :=
  if q.day.stamp < accountDate q.security a then .outside
  else if evidence q a ts ls then
    let records := ts.filterMap fun t => (locate ls t.lot).map (line price q ls t)
    if records.any (fun l => l.lossBasis.centsNumerator < 0) then .needs missing
    else .ordinary ⟨averaging q.security a,designated,ls.any (unnotified q.security),
      covered q.security a,records⟩
  else .needs missing

def run (q : Disposal) : Outcome Calculation :=
  match locate q.inventory q.poolMemberLot with
  | none => .needs missing
  | some a =>
    let ls := inventory q a
    bill applied q a ls (tickets q ls a) (requested q a).isSome

def law (q : Disposal) (y : Outcome Calculation) :=
  (locate q.inventory q.poolMemberLot = none ∧ y = .needs missing) ∨
  ∃ a ∈ locate q.inventory q.poolMemberLot, y =
    bill weighted q a (account q a) (usedShares q (account q a) a) (ordered q a).isSome

theorem agrees (q : Disposal) (y : Outcome Calculation) : run q = y ↔ law q y := by
  have h : applied = weighted := funext fun n => funext fun s => funext (fractional_units n s)
  cases e : locate q.inventory q.poolMemberLot <;>
    simp [run,law,e,h,within_identical_account,oldest_or_designated,requested,ordered,instructions] <;>
    exact eq_comm
def drip : Plan := ⟨⟨2011,2,1⟩,true,true,true,1000⟩

def oldest : Lot :=
  ⟨1,1,8,100,41,⟨2011,2,1⟩,0,10,⟨10000,10000⟩,true,true,false,some drip,.taxpayerWrittenSelection,
    some ⟨88,true,true,true,true,true⟩,none,none⟩

def latest : Lot :=
  {oldest with
    id := 2, account := 101, acquired := ⟨2025,2,1⟩, units := 20
    coveredUnder6045gAndRegulations := true
    currentPlan := some {drip with dateAcquiredOrEnteredPlan := ⟨2025,2,1⟩}
    basisBeforeSale := ⟨40000,40000⟩}

def sample : Disposal :=
  ⟨⟨2025,12,31⟩,.stock none,1,[latest,oldest],⟨.none,[],none⟩,6,.moveToAnotherAccount 200⟩

theorem nominee_combines_plan_stock :
    run sample = .ordinary ⟨true,false,false,true,
      [⟨1,⟨2011,2,1⟩,6,⟨10200,1⟩,⟨10200,1⟩,none⟩]⟩ ∧
    run {sample with inventory := [latest,{oldest with
      singleAccount := none,election := .noncoveredReturnElection true}]} =
      .ordinary ⟨true,false,false,false,[⟨1,⟨2011,2,1⟩,6,⟨6200,1⟩,⟨6200,1⟩,none⟩]⟩ ∧
    run {sample with inventory := [latest,{oldest with lossGiftFmvAndWrittenFmvConsent := some (9000,false)}]} =
      .needs missing ∧
    enrolled {drip with minimumEveryDividendBps := 999} = false := by decide +kernel

def digitalSale : Disposal :=
  let a := {oldest with currentPlan := none, singleAccount := none, election := .noAverage}
  let b := {latest with
    currentPlan := none, singleAccount := none, election := .noAverage
    account := a.account, coveredUnder6045gAndRegulations := false}
  {sample with
    security := .digital, inventory := [b,a]
    selection := ⟨.digitalBooks 10 10 true false false,[⟨2,6⟩],none⟩
    event := .saleOrExchange 11450}

theorem recorded_unit_or_fifo :
    run digitalSale = .ordinary ⟨false,true,false,false,
      [⟨2,⟨2025,2,1⟩,6,⟨12000,1⟩,⟨12000,1⟩,some ⟨-550,1⟩⟩]⟩ ∧
    run {digitalSale with selection := ⟨.digitalBooks 11 10 true false false,[⟨2,6⟩],none⟩} =
      .ordinary ⟨false,false,false,false,[⟨1,⟨2011,2,1⟩,6,⟨6000,1⟩,⟨6000,1⟩,some ⟨5450,1⟩⟩]⟩ :=
    by decide +kernel

end TaxLaw.CheckFederalStockBasis
