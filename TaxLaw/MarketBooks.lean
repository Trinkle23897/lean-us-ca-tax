import TaxLaw.ReserveTax

namespace TaxLaw.Accounts
open SourceReading Lean

/-- Oldest layers first. Each layer is a quantity and total (not unit)
    cost. Only the last partially consumed layer may require rounding. -/
structure Layer where
  quantity : Nat
  extendedCost : Nat
  deriving Repr, ToJson, FromJson

def keepOldest : List Layer → Nat → Nat
  | [],_ => 0
  | v::vs,n => if n < v.quantity then DRD.ratio n v.quantity v.extendedCost
      else v.extendedCost + keepOldest vs (n-v.quantity)

structure Inventory where
  enteredValidly : Bool
  laterChangeAuthorizedOrCompelled : Bool
  firstYear : Bool
  openingBook : Nat
  older : List Layer
  purchases : List Layer
  onHand : Nat
  simplifiedElection : Bool
  priorReceiptsGroup : List Interest.Receipts
  retailerRetailMethod : Bool
  layersAndReportingVerified : Bool
  deriving Repr, ToJson, FromJson

def inLifo (q : Inventory) := q.enteredValidly && !q.laterChangeAuthorizedOrCompelled
def simplified (q : Inventory) :=
  inLifo q && q.simplifiedElection &&
    (q.priorReceiptsGroup.map Interest.annual).sum ≤ 5000000*27720*q.priorReceiptsGroup.length

def priceIndex (q : Inventory) :=
  if !simplified q then none else some (if q.retailerRetailMethod then "CPI" else "PPI")

def costOfLayers (p : Inventory) :=
  let cost := (p.older.map Layer.extendedCost).sum
  let layers := if p.firstYear then [Layer.mk (p.older.map Layer.quantity).sum cost] else p.older
  let closing := keepOldest (layers ++ p.purchases) p.onHand
  (closing,cost+(p.purchases.map Layer.extendedCost).sum-closing,
    if p.firstYear then (cost:Int)-p.openingBook else 0)

def lifo : Article "US:472" := ⟨direct (fun p => inLifo p && !simplified p) costOfLayers⟩
def smallPools : Article "US:474" := ⟨direct inLifo priceIndex⟩

structure Stock where
  methodApplied : Bool
  governmentIndex : Option String
  amountCarried : Option Nat
  costSold : Option Nat
  revaluationToSpreadOverThree : Option Int
  deriving Repr, ToJson, DecidableEq

def reportStock (q : Inventory) : Except String Stock := do
  let lots := q.older ++ q.purchases
  if !q.layersAndReportingVerified || q.onHand > (lots.map Layer.quantity).sum ||
     (!q.firstYear && q.openingBook != (q.older.map Layer.extendedCost).sum) ||
     lots.any (fun l => l.quantity == 0) || q.priorReceiptsGroup.length > 3 ||
     q.priorReceiptsGroup.any (fun r => r.months == 0 || r.months > 12 || r.gross < r.returnsAndAllowances) then
    throw "Check reporting conformity, prices, historical application and net grouped receipts"
  if !inLifo q || simplified q then return ⟨inLifo q,priceIndex q,none,none,none⟩
  let a := costOfLayers q
  return ⟨true,none,some a.1,some a.2.1,some a.2.2⟩

def lifoCase (first simplifiedElection : Bool) (extra := 0) : Inventory :=
  ⟨true,false,first,2000,[⟨100,800⟩,⟨100,1200⟩],[⟨50,700⟩],100,simplifiedElection,
    [⟨12,5000000,0⟩,⟨12,5000000,0⟩,⟨12,5000000+extra,0⟩],false,true⟩

theorem opening_treatment :
    (costOfLayers (lifoCase true false)).1 = 1000 ∧
    (costOfLayers (lifoCase false false)).1 = 800 ∧
    priceIndex (lifoCase false true) = some "PPI" ∧
    priceIndex (lifoCase false true 1) = none := by decide +kernel

structure Liquidation where
  electionApprovedInterruption : Bool
  replacementInClosingStockLatestFirst : Bool
  yearSince : Nat
  lastAllowedByNotice : Nat
  previousCostForReplaced : Nat
  totalCostOfReplacement : Nat

def replaceItem (p : Liquidation) :=
  ((p.previousCostForReplaced:Int)-p.totalCostOfReplacement,p.previousCostForReplaced)
def corrective : Article "US:473" :=
  ⟨direct (fun p => p.electionApprovedInterruption && p.replacementInClosingStockLatestFirst &&
     p.yearSince > 0 && p.yearSince ≤ min p.lastAllowedByNotice 3) replaceItem⟩

inductive Participant where | dealerSecurity | traderSecurity | dealerCommodity | traderCommodity | investor
  deriving DecidableEq, Repr, FromJson, ToJson
structure Holding where
  participant : Participant
  validFederalElectionInTrade : Bool
  offeredSeparateStateElection : Bool
  eligibleSecurityOrCommodity : Bool
  identifiedTimely : Bool
  dealerExceptionOrUnconnectedTrade : Bool
  valueWhenExceptionEnded : Option Nat
  stockInTrade : Bool
  costUS : Nat
  costCA : Nat
  marketAtClose : Nat
  rolesOrdinaryAndYearEndHeldVerified : Bool
  deriving Repr, ToJson, FromJson

def useMarket (x : Holding) :=
  x.eligibleSecurityOrCommodity &&
  (x.participant == .dealerSecurity || (x.validFederalElectionInTrade && x.participant != .investor))
def identified (x : Holding) := x.identifiedTimely && x.dealerExceptionOrUnconnectedTrade

structure Mark where
  marked : Bool
  inventory : Bool
  current : Int
  newBook : Int
  deriving Repr, ToJson, DecidableEq

def market (ca : Bool) (s : Holding) :=
  let enabled := useMarket s && !(identified s && s.valueWhenExceptionEnded.isNone)
  let basis := if ca then s.costCA else s.costUS
  let post := if identified s then s.valueWhenExceptionEnded.getD basis else basis
  let delta := if enabled then (s.marketAtClose:Int)-post else 0
  Mark.mk enabled (enabled && s.stockInTrade) delta (basis+delta)

def federalMTM : Article "US:475" := ⟨direct Holding.rolesOrdinaryAndYearEndHeldVerified (market false)⟩
def markHere : Article "CA:17570" := ⟨direct Holding.rolesOrdinaryAndYearEndHeldVerified (market true)⟩
def dealerHere : Article "CA:24710" := ⟨markHere.rule⟩

theorem no_state_only (s : Holding) (flag : Bool) :
    market true {s with offeredSeparateStateElection := flag} = market true s := rfl

structure Marked where
  federal : Mark
  state : Mark
  rejectedIndependentElection : Bool
  deriving Repr, ToJson, DecidableEq

def marketBoth (p : Holding) : Except String Marked := do
  let us := market false p
  let ca := market true p
  if !p.rolesOrdinaryAndYearEndHeldVerified || us.newBook < 0 || ca.newBook < 0 ||
      (p.valueWhenExceptionEnded.isSome && !identified p) ||
      (p.stockInTrade && (identified p || p.participant != .dealerSecurity)) then
    throw "Check scope, election, timely identification, change of use and gain character"
  return ⟨us,ca,p.offeredSeparateStateElection⟩

def positionCase (us timely : Bool) (removed := false) : Holding :=
  ⟨.traderSecurity,us,true,true,timely,true,if removed then some 95000 else none,
    false,70000,80000,102000,true⟩

theorem identification :
    market true (positionCase true true true) = ⟨true,false,7000,87000⟩ ∧
    (market false (positionCase true true)).current = 0 ∧
    (market false (positionCase true false)).current = 32000 := by decide +kernel

end TaxLaw.Accounts
