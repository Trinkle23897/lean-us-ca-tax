import TaxLaw.ClosingYearTax

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

inductive TradingVenue where
  | national | domesticFutures | designated | unqualified
  deriving Repr, DecidableEq, ToJson, FromJson

inductive TradingRight where
  | priceSettledFuture (daily : Bool)
  | currency (movesWithCurrency tradedFuture interbank armsLength : Bool)
  | listedOption (issuerRight buysOrSellsStock linkedStockOrNarrowIndex : Bool)
  | securityFutureOrOption | swap | other
  deriving Repr, DecidableEq, ToJson, FromJson

structure DealerStatus where
  nationalMaker : Bool := false
  equivalentDetermination : Bool := false
  registeredHere : Bool := false
  ordinaryCourse : Bool := false
  futuresFunctionsConfirmed : Bool := false
  deriving Repr, ToJson, FromJson

inductive ManagementParticipation where
  | limited | active | familyOfActive | fiveYears | estate | administrativeTreatment
  deriving Repr, DecidableEq, ToJson, FromJson

structure HedgingAllocation where
  corporationOtherThanS : Bool := false
  lossShares : List (ManagementParticipation × Nat) := []
  thisLimitedShare : Bool := false
  stockOr465 : Bool := false
  businessTaxableBeforeHedge : Nat := 0
  hedgeDeductions : Nat := 0
  hedgeRevenue : Nat := 0
  unrecognizedHedgeGains : Nat := 0
  deriving Repr, ToJson, FromJson

def limitedShare (p : HedgingAllocation) (k : ManagementParticipation) :=
  ((p.lossShares.filter (·.1 == k)).map (·.2)).sum
def lossSyndicate (p : HedgingAllocation) :=
  !p.corporationOtherThanS && 100*limitedShare p .limited > 35*(p.lossShares.map (·.2)).sum
def carryHedgeLoss (p : HedgingAllocation) :=
  if p.thisLimitedShare && p.stockOr465 then
    min (p.hedgeDeductions-p.hedgeRevenue) p.unrecognizedHedgeGains - p.businessTaxableBeforeHedge
  else 0

inductive MarkOccasion where
  | yearEnd | transfer | termination | exerciseDelivery | deemedByStraddleDelivery
  deriving Repr, DecidableEq, ToJson, FromJson

structure ExchangeMark where
  right : TradingRight
  venue : TradingVenue
  dealer : DealerStatus := {}
  hedge : HedgingAllocation := {}
  kind : MarkOccasion := .yearEnd
  day : California.Date
  eventValueSinceOpening : Int
  priorIncluded : Int
  offsets1256 : Nat := 0
  otherOffsets : Nat := 0
  noLargerStraddle : Bool := true
  allTimelyMarkedMixedPositions : Bool := false
  mixedElectionInEffect : Bool := false
  identifiedHedge : Bool := false
  everIdentifiedPersonalProperty : Bool := false
  otherwiseOrdinary : Bool := false
  tradedAgainstOrdinaryLossAsset : Bool := false
  verifiedValuesClassificationsAndTaxPeriod : Bool
  deriving Repr, ToJson, FromJson

def listedDealer (d : DealerStatus) :=
  (d.nationalMaker || d.equivalentDetermination) && d.registeredHere && d.ordinaryCourse

def listedRight (x : ExchangeMark) : Markets.Instrument :=
  let listed := x.venue != .unqualified
  match x.right with
  | .priceSettledFuture daily => .regulatedFuture daily listed
  | .currency s t i p => .currency s t i p
  | .listedOption issuer stock link => .listedOption (listed && !issuer) (stock || link) (listedDealer x.dealer)
  | .securityFutureOrOption => .securitiesFuture (listed && x.dealer.ordinaryCourse && x.dealer.futuresFunctionsConfirmed)
  | .swap => .swapOrSimilar
  | .other => .other

def establishedMark (x : ExchangeMark) : Option Markets.Contract := do
  let k := listedRight x
  let dollarChange := x.eventValueSinceOpening-x.priorIncluded
  guard (x.verifiedValuesClassificationsAndTaxPeriod && x.day.valid2025 &&
    (x.kind != .deemedByStraddleDelivery || x.offsets1256>0))
  let election := x.mixedElectionInEffect && x.otherOffsets>0 && x.allTimelyMarkedMixedPositions
  let ordinary := x.otherwiseOrdinary || (dollarChange>0 && x.everIdentifiedPersonalProperty)
  return ⟨k,x.identifiedHedge,lossSyndicate x.hedge,election,ordinary,
    x.hedge.thisLimitedShare,x.eventValueSinceOpening,x.priorIncluded⟩

def markSection (x : ExchangeMark) : Option Markets.Entry := do
  let c ← establishedMark x
  guard (Markets.mark c)
  return Markets.marked c

def markScopeRows (x : ExchangeMark) (c : Markets.Contract) (ok : Bool) : TradeRows :=
  let eligible := ok && Markets.section1256 c.kind
  let future := x.right == .securityFutureOrOption
  let mtm := ok && Markets.mark c
  let event := mtm && x.kind != .yearEnd
  let election := eligible && c.validMixedStraddleElection
  let e := Markets.marked c
  let split := mtm && !c.otherwiseOrdinary && !(Markets.dealerPosition c.kind && c.limitedPartnerOrEntrepreneur)
  let currency := match c.kind with | .currency .. => true | _ => false
  let listed := match c.kind with | .listedOption .. => true | _ => false
  let delivery := x.kind == .exerciseDelivery || x.kind == .deemedByStraddleDelivery
  [[impactIf mtm e,checkIf (!ok) "Verify last business day valuation, terminations and prior marks"],
   [dateIf (mtm && !event) x.day,valueIf (mtm && !event) x.eventValueSinceOpening],
   [valueIf mtm (Markets.increment c)],
   [traceIf split "Aggregate capital contracts for the year before splitting"],
   [ratioIf split (2*e.net) 5],[ratioIf split (3*e.net) 5],
   [traceIf (mtm && x.offsets1256>0 && x.otherOffsets==0 && x.noLargerStraddle)
    "All positions covered. Exclude §1092 and §263(g)"],
   [traceIf eligible "Section 1256 instrument"],
   [traceIf (eligible && !listed && !currency && !future) "Regulated future"],
   [traceIf (eligible && currency) "Eligible currency"],
   [traceIf (eligible && listed && !Markets.dealerPosition c.kind) "Nonequity option"],
   [traceIf (eligible && listed && Markets.dealerPosition c.kind) "Dealer equity option"],
   [traceIf (eligible && future) "Dealer securities future or option"],
   [traceIf (ok && !eligible) "Outside §1256"],
   [traceIf (future && !eligible) "Nondealer security futures and their options excluded"],
   [traceIf (x.right == .swap) "Swap or similar excluded contract"],
   [dateIf event x.day],[traceIf (event && delivery) "Test straddle delivery"],
   [countIf (eligible && x.offsets1256>0) (1+x.offsets1256)],
   [dateIf (event && delivery) x.day],
   [dateIf (event && delivery && x.offsets1256>0) x.day,
    traceIf (event && delivery && x.offsets1256>0) "Mark other covered contracts in the straddle"],
   [valueIf event x.eventValueSinceOpening],
   [traceIf election "Exclude all mixed-straddle covered contracts"],
   [traceIf x.mixedElectionInEffect "Timely prescribed election"],
   [traceIf x.mixedElectionInEffect "Continues absent consent to revoke"],
   [traceIf (eligible && x.otherOffsets>0 && x.allTimelyMarkedMixedPositions) "Mixed straddle"],
   [countIf eligible x.otherOffsets],
   [traceIf x.allTimelyMarkedMixedPositions "Identify positions by close of first acquisition day"]]

def hedgeMarkRows (x : ExchangeMark) (c : Markets.Contract) (ok : Bool) : TradeRows :=
  let p := x.hedge
  let hedge := ok && x.identifiedHedge && !lossSyndicate p
  let loss := p.hedgeDeductions-p.hedgeRevenue
  let constrained := hedge && p.thisLimitedShare && p.stockOr465
  let syndicate := ok && lossSyndicate p
  let share := fun k => valueIf ok (limitedShare p k)
  let mtm := ok && Markets.mark c
  let allShort := mtm && Markets.dealerPosition c.kind && p.thisLimitedShare && !c.otherwiseOrdinary
  let gain := Markets.increment c
  [[traceIf hedge "Identified hedge outside annual mark"],[traceIf x.identifiedHedge "Timely §1221(b)(2)(A) hedge"],
   [traceIf syndicate "Syndicate outside hedge exception"],
   [share .limited,traceIf syndicate "Over 35% of annual losses to limited interests"],
   [traceIf ok "Exclude active and protected interests"],
   [share .active],[share .familyOfActive],[share .fiveYears],[share .estate],[share .administrativeTreatment],
   [traceIf ok "Count legally adopted children for the family exception"],
   [valueIf constrained (loss-carryHedgeLoss p)],[valueIf constrained (carryHedgeLoss p)],
   [valueIf constrained (loss-p.unrecognizedHedgeGains)],
   [traceIf constrained "Stock, securities or §465(a)(1) taxpayer"],
   [valueIf hedge loss],[valueIf hedge p.hedgeDeductions],[valueIf hedge p.hedgeRevenue],
   [valueIf hedge p.unrecognizedHedgeGains],
   [traceIf (x.everIdentifiedPersonalProperty && gain>0) "Gain on ever-identified personal property is ordinary"],
   [valueIf (mtm && c.otherwiseOrdinary) gain],
   [impactIf (mtm && !c.otherwiseOrdinary && !x.tradedAgainstOrdinaryLossAsset) (Markets.marked c)],
   [traceIf x.tradedAgainstOrdinaryLossAsset "Exempt from contract-trading capital presumption"],
   [traceIf ok "Related contract trading alone cannot determine underlying character"],
   [traceIf allShort "Limited interest dealer allocation"],[traceIf allShort "Exclude ordinary 40/60 split"],
   [valueIf allShort gain],[traceIf (mtm && x.kind == .yearEnd && gain<0) "Exclude §1091 on mark loss"]]

def marketTermsRows (x : ExchangeMark) : TradeRows :=
  let k := listedRight x
  let venue := x.venue
  let valid := venue != .unqualified
  let dealer := x.dealer
  let included := Markets.section1256 k
  let future := x.right == .securityFutureOrOption
  let daily := x.right == .priceSettledFuture true
  let currency := match x.right with | .currency .. => true | _ => false
  let (link,inter,arms) := match x.right with | .currency l t i a => (l && t,i,a) | _ => (false,false,false)
  let (listed,stock,narrow) := match x.right with
    | .listedOption issuer shares value => (valid && !issuer,shares,value)
    | _ => (false,false,false)
  let equity := listed && (stock || narrow)
  [[traceIf included "Defined contract"],
   [traceIf (daily && valid) "Margin-settled regulated future"],[traceIf daily "Daily mark controls margin"],
   [traceIf (daily && valid) "Qualified exchange"],[traceIf (included && currency) "Currency meets all tests"],
   [traceIf link "Delivery or settlement in a currency also traded in regulated futures"],
   [traceIf inter "Interbank trading"],[traceIf arms "Arm's-length interbank pricing"],
   [traceIf currency "Verify currency regulations and ordinary §988 treatment"],
   [traceIf (listed && !equity) "Listed nonequity"],[traceIf (equity && included) "Dealer equity"],
   [traceIf equity "Equity"],[traceIf (equity && dealer.ordinaryCourse) "Normal dealing activity"],
   [traceIf (equity && dealer.registeredHere) "Listed on dealer's registered exchange"],
   [traceIf listed "Traded under board rules, outside issuer purchase rights"],[traceIf equity "Equity option"],
   [traceIf stock "Buy or sell stock"],[traceIf narrow "Stock or narrow-index valuation"],
   [traceIf (listed && !equity) "Broad stock basket outside equity definition"],
   [traceIf valid "Qualified board"],[traceIf (venue == .national) "SEC-registered exchange"],
   [traceIf (venue == .domesticFutures) "CFTC contract market"],[traceIf (venue == .designated) "Approved market"],
   [traceIf dealer.nationalMaker "Registered options market maker or specialist"],
   [traceIf dealer.equivalentDetermination "Approved equivalent dealer functions"],
   [traceIf (future && included) "Dealer security future or option"],
   [traceIf (future && dealer.ordinaryCourse) "Ordinary-course dealing"],
   [traceIf (future && valid) "Qualified market"],
   [traceIf (future && dealer.futuresFunctionsConfirmed) "Secretary found equivalent dealer functions"],
   [traceIf future "Use §1234B security future definition"]]

def marketMarkRows (x : ExchangeMark) : TradeRows :=
  let result := establishedMark x
  let c := result.getD (Markets.crude 0 0)
  markScopeRows x c result.isSome ++ hedgeMarkRows x c result.isSome ++ marketTermsRows x

def broadOption (narrow : Bool) : ExchangeMark :=
  {right := .listedOption false false narrow,venue := .national,day := ⟨2025,12,31⟩,
   eventValueSinceOpening := 6000,priorIncluded := 7000,verifiedValuesClassificationsAndTaxPeriod := true}

def hedgeWithPartners (limited : Nat) : HedgingAllocation :=
  {lossShares := [(.limited,limited),(.fiveYears,100-limited)],thisLimitedShare := true,stockOr465 := true,
   businessTaxableBeforeHedge := 5000,hedgeDeductions := 14000,hedgeRevenue := 2000,unrecognizedHedgeGains := 9000}

theorem index_type_controls_mark :
    (markSection (broadOption false)).map (·.capital) = some ⟨-400,-600⟩ ∧
    markSection (broadOption true) = none ∧
    markSection {broadOption false with right := .swap} = none := by decide +kernel

theorem limited_loss_fraction_and_carry :
    let covered := fun n => markSection {broadOption false with identifiedHedge := true,hedge := hedgeWithPartners n}
    (covered 35).isNone ∧ (covered 36).isSome ∧ carryHedgeLoss (hedgeWithPartners 35) = 4000 :=
  by decide +kernel

inductive QualifiedMarketFacts where
  | qualifiedContract (facts : ExchangeMark)
  deriving Repr, ToJson, FromJson

def futuresRecognitionPlan : QualifiedMarketFacts → Plan TradeEffect
  | .qualifiedContract x => ⟨"US:1256",marketMarkRows x⟩

abbrev futuresRecognitionRule := readPlan futuresRecognitionPlan
theorem futuresRecognition_cases (k : String) (x : QualifiedMarketFacts) (v : Judgments TradeEffect) :
    resolve (futuresRecognitionRule k) x = some v ↔ permits (futuresRecognitionRule k) x v :=
  prescribed_effect _ _ _

end TaxLaw.BusinessCreditsLaw
