import TaxLaw.MarketEntries

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw
open California (Date)
open Markets (Entry laterYear possible resetLots resetDate)

structure RelatedShortLot where
  acquired : Date
  disposed : Option Date
  quantity : Nat
  spouse : Bool
  /-- Substantial identity and capital status established before
      the independent delivery-month and spousal tests. -/
  capitalIncludingWhenIssuedOrRightToAcquire : Bool
  sameDeliveryMonth : Bool
  arbitrageAtCloseOfOpeningDay : Bool
  deriving Repr, ToJson, FromJson

/-- Price one closing block at a homogeneous unit price. Report a
    §1233(c) put through the option entry point for premium basis. -/
structure BorrowedPosition where
  opened : Date
  closed : Date
  coverAcquired : Date
  units : Nat
  proceeds : Nat
  closeCost : Nat
  deliveredCapital : Bool
  lots : List RelatedShortLot
  separatedByDecree : Bool := false
  eligibleStockSecurityOrFuture : Bool := true
  securitiesFutureSell : Bool := false
  put : Bool := false
  separate1092 : Bool := false
  commodityFuture : Bool := false
  commodityHedge : Bool := false
  exactlyPairedOtherMarketUnits : Nat := 0
  securityDealerStock : Bool := false
  identifiedArbitrage : Bool := false
  netShortFromDisposingArbitrageAssets : Nat := 0
  closedByWorthlessness : Bool := false
  irsNotified : Option Date := none
  returnFiled : Option Date := none
  factsDatesAndHomogeneousPricesVerified : Bool
  deriving Repr, ToJson, FromJson

def matchingLots (s : BorrowedPosition) :=
  s.lots.filter (fun p => p.capitalIncludingWhenIssuedOrRightToAcquire &&
    (!s.commodityFuture || p.sameDeliveryMonth) && (!s.separatedByDecree || !p.spouse) &&
    p.acquired.stamp ≤ s.closed.stamp && p.disposed.all (·.stamp ≥ s.opened.stamp))

def earlierShortLot (arb : Bool) (x y : RelatedShortLot) : Bool :=
  if arb && x.arbitrageAtCloseOfOpeningDay != y.arbitrageAtCloseOfOpeningDay
  then x.arbitrageAtCloseOfOpeningDay
  else x.acquired.stamp ≤ y.acquired.stamp

def dealerResets (s : BorrowedPosition) :=
  s.securityDealerStock && (California.Statute.plusDays 20 s.opened).stamp < s.closed.stamp

def worthlessFloor (s : BorrowedPosition) : Option Date :=
  if !s.closedByWorthlessness then none else
  match s.irsNotified.map (ISO.afterMonths · 36),s.returnFiled.map (ISO.afterMonths · 72) with
  | none,b => b
  | a,none => a
  | some a,some b => some (resetDate a b)

structure ShortCharacter where
  recent : Nat
  longAtOpening : Nat
  overriddenUnits : Nat
  /-- Reset order, original acquisition date, quantity, new start. -/
  periods : List (Date × Nat × Date)
  recognized : Entry
  deriving Repr, DecidableEq, ToJson

def characterizeShort (s : BorrowedPosition) : Option ShortCharacter := do
  guard (s.factsDatesAndHomogeneousPricesVerified && !s.commodityHedge && s.units>0 &&
    possible s.opened s.closed && possible s.coverAcquired s.closed &&
    (s.commodityFuture || s.exactlyPairedOtherMarketUnits == 0) &&
    (!s.closedByWorthlessness || s.proceeds ≥ s.closeCost) &&
    s.irsNotified.all (possible s.closed) && s.returnFiled.all (possible s.closed) &&
    s.lots.all (fun p => p.acquired.valid && p.disposed.all (possible p.acquired) &&
      (!p.arbitrageAtCloseOfOpeningDay || p.acquired.stamp ≤ s.opened.stamp)))
  let special := s.eligibleStockSecurityOrFuture && !s.separate1092
  let available := if special then s.units-s.exactlyPairedOtherMarketUnits else 0
  let candidate := matchingLots s
  let old := candidate.filter (fun p => laterYear p.acquired s.opened)
  let new := (candidate.filter (fun p => !laterYear p.acquired s.opened)).mergeSort
    (earlierShortLot s.identifiedArbitrage)
  let reset := if s.deliveredCapital then new
    else if dealerResets s then new.filter (fun p => p.acquired.stamp ≤ s.opened.stamp) else []
  let numbers := resetLots available (reset.map (·.quantity))
  let periods := ((reset.zip numbers).filter (fun v => decide (v.2>0))).map (fun (p,n) =>
    (p.acquired,n,resetDate s.closed (p.disposed.getD s.closed)))
  let recent := (new.map (·.quantity)).sum
  let held := (old.map (·.quantity)).sum
  let total := (s.proceeds:Int)-s.closeCost
  let limit := if total > 0 then recent else if total < 0 then held else 0
  let specialUnits := if s.deliveredCapital then min available limit else 0
  let forcedAmount := (total.natAbs*specialUnits+s.units/2)/s.units
  let profit := if total < 0 then -(forcedAmount:Int) else (forcedAmount:Int)
  let rem := total-profit
  let contract := Markets.Short.mk s.opened s.closed s.coverAcquired (held>0) (recent>0)
    profit.toNat (-profit).toNat
  let defaultLong := !s.securitiesFutureSell && laterYear s.coverAcquired s.closed
  let entry := if s.deliveredCapital then (Markets.soldShort contract).plus (Markets.categorized defaultLong rem)
    else {ordinary := total}
  return ⟨recent,held,specialUnits,periods,entry⟩

def shortSaleParagraphs (s : BorrowedPosition) : TradeRows :=
  let priced := characterizeShort s
  let d := priced.getD ⟨0,0,0,[],{}⟩
  let ok := priced.isSome
  let selected := ok && s.eligibleStockSecurityOrFuture && !s.separate1092
  let dealer := selected && s.securityDealerStock
  let arb := selected && s.identifiedArbitrage
  let forfeited := ok && s.closedByWorthlessness
  let changed := (d.periods.map (·.2.1)).sum
  let floor := worthlessFloor s
  [[impactIf ok d.recognized,checkIf (!ok && !s.commodityHedge) "Verify identity, dates and prices of the closing block"],
   [countIf selected d.recent],[countIf (selected && s.proceeds>s.closeCost) d.overriddenUnits],
   [countIf selected changed] ++ d.periods.flatMap (fun r =>
     [dateIf selected r.1,countIf selected r.2.1,dateIf selected r.2.2]),
   [traceIf s.put "Fixed-price put treated as short until exercise or expiration"],
   [traceIf s.put "Check same-day identified put first. Add unused premium to identified basis."],
   [countIf (selected && s.proceeds<s.closeCost) d.overriddenUnits],
   [countIf ok (s.units-d.overriddenUnits)],[countIf selected (d.recent+d.longAtOpening)],
   [traceIf selected "Capital securities, including when-issued, and commodity futures outside §1092(b)"],
   [traceIf s.commodityFuture "Exclude a different contract delivery month"],
   [traceIf (selected && !s.separatedByDecree) "Attribute spouse holdings"],
   [traceIf selected "Include contracts to acquire identical securities"],
   [dateIf s.securitiesFutureSell s.closed],
   [countIf s.commodityFuture (min s.units s.exactlyPairedOtherMarketUnits)],
   [traceIf dealer "Dealer stock short"],
   [countIf dealer ((matchingLots s).filter (fun p =>
     p.acquired.stamp ≤ s.opened.stamp && !laterYear p.acquired s.opened)).length],
   [dateIf (dealer && dealerResets s) s.closed],[countIf (dealer && dealerResets s) changed],
   [traceIf dealer "Apply dealer definitions"],[traceIf (dealer && s.put) "Include fixed-price puts"],
   [traceIf dealer "Include shares, convertibles and subscription rights"],
   [traceIf arb "Apply arbitrage priority to holding-period reset"],
   [countIf arb changed,traceIf arb "Identical arbitrage units at opening-day close first"],
   [countIf arb s.netShortFromDisposingArbitrageAssets,traceIf (arb && s.netShortFromDisposingArbitrageAssets>0)
     "Open a deemed short on the disposition date"],
   [traceIf arb "Include contractual rights to receive assets"],
   [traceIf arb "Identified trades capturing a contemporaneous price difference"],
   [traceIf s.commodityHedge "Commodity futures hedge excluded"],
   [traceIf forfeited "Deemed close"],[dateIf forfeited s.opened],[dateIf forfeited s.closed],
   [impactIf forfeited d.recognized],[traceIf forfeited "Short remained open at substantial worthlessness"],
   [dateIf (forfeited && floor.isSome) (floor.getD s.closed)],
   [dateIf (forfeited && s.irsNotified.isSome) (ISO.afterMonths (s.irsNotified.getD s.closed) 36)],
   [dateIf (forfeited && s.returnFiled.isSome) (ISO.afterMonths (s.returnFiled.getD s.closed) 72)],
   [traceIf forfeited "Assess attributable deficiency before applicable minimum date despite other bars"]]

def partialShort (spouseSeparated : Bool) : BorrowedPosition :=
  {opened := ⟨2024,7,5⟩,closed := ⟨2025,2,3⟩,coverAcquired := ⟨2025,2,3⟩,
   units := 100,proceeds := 7000,closeCost := 9000,deliveredCapital := true,
   lots := [⟨⟨2021,1,8⟩,none,25,true,true,true,false⟩,⟨⟨2025,2,3⟩,none,100,false,true,true,false⟩],
   separatedByDecree := spouseSeparated,factsDatesAndHomogeneousPricesVerified := true}

theorem spouse_assignment_limited_by_quantity :
    (characterizeShort (partialShort false)).map (·.recognized.capital) = some ⟨-1500,-500⟩ ∧
    (characterizeShort (partialShort true)).map (·.recognized.capital) = some ⟨-2000,0⟩ :=
  by decide +kernel

end TaxLaw.BusinessCreditsLaw
