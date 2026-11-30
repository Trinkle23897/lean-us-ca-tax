import TaxLaw.InvestmentOptionExits

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)
open Markets (Entry)

structure ContractEnd where
  opened : California.Date
  ended : California.Date
  underlyingCapital : Bool
  rightOtherThanSecurityFuture : Bool
  capital1256 : Bool
  debtRetirement : Bool
  netSinceLastMark : Int
  terminationAndNoCharacterOverrides : Bool
  deriving Repr, ToJson, FromJson

def priceTermination (x : ContractEnd) : Option Entry := do
  guard (Markets.possible x.opened x.ended && x.terminationAndNoCharacterOverrides &&
    Markets.terminationCapital x.underlyingCapital x.rightOtherThanSecurityFuture x.capital1256 x.debtRetirement)
  return if x.capital1256 then Markets.fortySixty x.netSinceLastMark
    else Markets.categorized (Markets.laterYear x.opened x.ended) x.netSinceLastMark

def contractEndRows (x : ContractEnd) : TradeRows :=
  let r := priceTermination x
  let right := x.underlyingCapital && x.rightOtherThanSecurityFuture
  [[dateIf r.isSome x.ended,checkIf (!x.terminationAndNoCharacterOverrides)
      "Establish contract termination and competing character rules"],
   [valueIf (r.isSome && right) x.netSinceLastMark],
   [valueIf (r.isSome && !right && x.capital1256) x.netSinceLastMark],
   [impactIf r.isSome (r.getD {}),traceIf x.debtRetirement "Apply retirement rules under §1271"]]

structure SecurityFuturesExit where
  meetsExchangeActDefinition : Bool
  opened : California.Date
  ended : California.Date
  netSinceLastMark : Int
  toSell : Bool
  capital : Bool
  ordinaryInventoryOrHedge : Bool := false
  otherwiseOrdinary : Bool := false
  differentTermByRegulation : Bool := false
  closesShort : Option BorrowedPosition := none
  dealer1256 : Bool := false
  deriving Repr, ToJson, FromJson

def priceStockFuture (x : SecurityFuturesExit) : Option Entry := do
  guard (x.meetsExchangeActDefinition && Markets.possible x.opened x.ended &&
    !x.differentTermByRegulation && !x.dealer1256)
  if x.ordinaryInventoryOrHedge || x.otherwiseOrdinary then return {ordinary := x.netSinceLastMark}
  match x.closesShort with
  | none =>
    Markets.securitiesExit x.toSell x.capital (Markets.laterYear x.opened x.ended) false false x.netSinceLastMark
  | some short =>
    guard (x.toSell && short.securitiesFutureSell && short.deliveredCapital == x.capital &&
      short.opened == x.opened && short.closed == x.ended &&
      (short.proceeds:Int)-short.closeCost == x.netSinceLastMark)
    return (← characterizeShort short).recognized

def securityFutureRows (x : SecurityFuturesExit) : TradeRows :=
  let e := priceStockFuture x
  let excluded := x.ordinaryInventoryOrHedge || x.otherwiseOrdinary
  [[impactIf (e.isSome && !excluded) (e.getD {}),
    checkIf (e.isNone && !x.dealer1256) "Verify security future, dates and any short or straddle overrides"],
   [impactIf (e.isSome && excluded) (e.getD {})],
   [traceIf x.ordinaryInventoryOrHedge "Inventory or identified hedge"],
   [traceIf x.otherwiseOrdinary "Ordinary income independent of this section"],
   [valueIf (e.isSome && x.toSell && x.capital && !excluded) (e.getD {}).capital.short],
   [traceIf x.meetsExchangeActDefinition "Security future under Exchange Act §3(a)(55)(A)"],
   [traceIf x.meetsExchangeActDefinition "Exclude from commodity futures"],
   [checkIf x.differentTermByRegulation "Apply special §1092(b) or §1234B regulations"],
   [traceIf x.dealer1256 "Apply §1256 dealer contract requirements"]]

def expiredRight (debt : Bool) : ContractEnd :=
  ⟨⟨2023,1,1⟩,⟨2025,2,3⟩,true,true,false,debt,2500,true⟩

def sellStockFuture (sale : Bool) : SecurityFuturesExit :=
  {meetsExchangeActDefinition := true,opened := ⟨2023,1,1⟩,ended := ⟨2025,2,3⟩,
   netSinceLastMark := 5000,toSell := sale,capital := true}

theorem stock_futures_and_retirement_character :
    (priceStockFuture (sellStockFuture true)).map (·.capital.short) = some 5000 ∧
    (priceStockFuture (sellStockFuture false)).map (·.capital.long) = some 5000 ∧
    (priceTermination (expiredRight false)).map (·.capital.long) = some 2500 ∧
    priceTermination (expiredRight true) = none := by decide +kernel

inductive SecurityClosingFacts where
  | shortBorrow (facts : BorrowedPosition)
  | optionDisposition (facts : SecurityOption)
  | rightEnds (facts : ContractEnd)
  | securityFuture (facts : SecurityFuturesExit)
  deriving Repr, ToJson, FromJson

def securityClosingsPlan : SecurityClosingFacts → Plan TradeEffect
  | .shortBorrow x => ⟨"US:1233",shortSaleParagraphs x⟩
  | .optionDisposition x => ⟨"US:1234",optionExitParagraphs x⟩
  | .rightEnds x => ⟨"US:1234A",contractEndRows x⟩
  | .securityFuture x => ⟨"US:1234B",securityFutureRows x⟩

abbrev securityClosingsRule := readPlan securityClosingsPlan
theorem securityClosings_cases (k : String) (x : SecurityClosingFacts) (v : Judgments TradeEffect) :
    resolve (securityClosingsRule k) x = some v ↔ permits (securityClosingsRule k) x v :=
  prescribed_effect _ _ _

end TaxLaw.BusinessCreditsLaw
