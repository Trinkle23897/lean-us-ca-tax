import TaxLaw.SecurityClosings

namespace TaxLaw.BusinessCreditsLaw
open Lean Markets
open ReturnsAndCollectionLaw (Resolution resolve permits prescribed_effect)

/-- Keep each §1256 capital item unsplit until computing the taxable
    year's Form 6781 net. Basis-only exercises report zero gain. -/
structure CapitalMarketItem where
  for6781 : Int
  other : Entry
  deriving Repr, DecidableEq, ToJson

def classifyCapitalClose : SecurityClosingFacts → Option CapitalMarketItem
  | .shortBorrow x => do
    guard (x.closed.valid2025 && x.deliveredCapital && !x.securityDealerStock && !x.separate1092)
    return ⟨0,(← characterizeShort x).recognized⟩
  | .optionDisposition x => do
    guard (x.terms.terminated.valid2025 && x.terms.underlyingCapital && !x.saleGainOtherwiseOrdinary)
    let v ← priceSecurityOption x
    match x.settlement with
    | .exerciseOn1256 true _ => return ⟨v.recognized.net,{}⟩
    | _ => return ⟨0,v.recognized⟩
  | .rightEnds x => do
    guard x.ended.valid2025
    let v ← priceTermination x
    return if x.capital1256 then ⟨v.net,{}⟩ else ⟨0,v⟩
  | .securityFuture x => do
    guard (x.ended.valid2025 && x.capital && !x.ordinaryInventoryOrHedge && !x.otherwiseOrdinary)
    return ⟨0,← priceStockFuture x⟩

structure YearEndPositions where
  fullMarks : List Contract := []
  closed : List SecurityClosingFacts := []
  deriving Repr, ToJson, FromJson

def priceYearEnd (q : YearEndPositions) : Option Entry := do
  guard (q.fullMarks.all (fun c => mark c && !c.otherwiseOrdinary && !c.limitedPartnerOrEntrepreneur &&
    !dealerPosition c.kind && !c.syndicate && !c.bonaFideIdentifiedHedge))
  let items ← q.closed.mapM classifyCapitalClose
  let annual := (q.fullMarks.map increment).sum+(items.map (·.for6781)).sum
  return combined (fortySixty annual::items.map (·.other))

inductive ClosingYear where
  | conventional (original : TradingYear)
  | separate (resident : Personal.Input) (positions : Four YearEndPositions)
      (passiveNoDuplicatedEventsUnresolvedStraddlesOrCarrybacks : Bool)
  deriving Repr, ToJson, FromJson

def settleClosingYear : ClosingYear → Option TaxedPositions
  | .conventional x => do
    let t ← (settle x).toOption
    return positionReturn (dual t.totalIncome t.totalIncome) t.owner
  | .separate taxpayer books ok => do
    guard ok
    passivePositions taxpayer (← priceFour books priceYearEnd)

def closingIncomeRule (k : String) (q : ClosingYear) : Option (Resolution TaxedPositions) := do
  guard (["US:1233","US:1234","US:1234A","US:1234B","US:1256"].contains k)
  let r ← settleClosingYear q
  return .onlyWhen true r r

theorem closingIncome_exact (k : String) (q : ClosingYear) (r : TaxedPositions) :
    resolve (closingIncomeRule k) q = some r ↔ permits (closingIncomeRule k) q r :=
  prescribed_effect _ _ _

def partialYearMarketTrade (stateBasis : Nat) : ClosingYear :=
  let make := fun b => YearEndPositions.mk [crude 6000 7000]
    [.optionDisposition {exercisedSecurity true false with stockBasis := b},
     .shortBorrow (partialShort false),.rightEnds (expiredRight false),.securityFuture (sellStockFuture true)]
  .separate (pay 204000) (dual (make 8000) (make stateBasis)) true

set_option maxRecDepth 100000
set_option maxHeartbeats 40000000

theorem resolve_exercises_before_dual_gain_netting :
    (settleClosingYear (partialYearMarketTrade 9000)).map (fun x =>
      (x.recognized.federal.capital,x.recognized.california.capital)) =
        some (⟨3100,4600⟩,⟨3100,3600⟩) ∧
    (settleClosingYear (.conventional (futures 6000))).map (·.recognized.federal.net) = some (-1000) :=
  by decide +kernel

end TaxLaw.BusinessCreditsLaw
