import TaxLaw.MarketEntries
import TaxLaw.ElectionContinuityForS
import TaxLaw.CurrencySources

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (Resolution resolve permits prescribed_effect)
inductive CurrencyAsset where
  | currency | deposit | debt | accrual | derivative
  deriving Repr, DecidableEq, ToJson, FromJson
structure CurrencySyndicate where
  minimumPartners : Nat
  highestTestedBP : Nat
  qualifyingIncome : Nat
  grossAll : Nat
  qualifiedPredecessors : Bool
  tradingOptions : Bool
  deMinimisCommodities : Bool
  electedAsOfStart : Bool
  netLossAfterElection : Bool
  noGeneralPartnerOrdinary : Bool
  profitIncentive : Bool
  taxExemptInterest : Bool
  relief7704e : Bool
  deriving Repr, DecidableEq, ToJson, FromJson

def fund988 (a : CurrencySyndicate) :=
  a.electedAsOfStart && (a.relief7704e || (a.qualifiedPredecessors && a.minimumPartners ≥ 20 &&
    a.highestTestedBP ≤ 2000 && a.tradingOptions && a.deMinimisCommodities &&
    a.qualifyingIncome ≤ a.grossAll && a.qualifyingIncome*10 ≥ 9*a.grossAll))

def currencyPortion (total movement : Int) :=
  if movement ≥ 0 then min (max 0 total) movement else max (min 0 total) movement

structure ExchangeComputation where
  denominated : Bool := true
  byReference : Bool := false
  excludedInstrument : Bool := false
  statutory1256 : Bool := false
  regulatedOrNonequity : Bool := false
  timelyPartnerElection : Bool := false
  eligibleSpecialContract : Bool := false
  deliveredValueLessBasisCents : Option Int := none
  riskOfProperty : Bool := false
  riskOfBorrowing : Bool := false
  designatedIntegrated : Bool := false
  integratedAmountCents : Option Int := none
  ordinaryAsInterest : Bool := false
  owner : ReceiptsLaw.WhereFX
  instrument : CurrencyAsset
  totalCents : Int
  booked : Option California.Date := none
  settled : Option California.Date := none
  loan : Option ReceiptsLaw.HighRate := none
  syndicate : Option CurrencySyndicate := none
  deriving Repr, FromJson, ToJson

structure CurrencyResults where
  fund : Bool
  marketInstead : Bool
  allShortTerm : Bool
  integrate : Bool
  integratedValue : Option Int
  effect : Overseas.FX
  residualCents : Int
  american : ReceiptsLaw.Located
  state : ReceiptsLaw.Located
  reclassifyInterest : Option (Bool × Nat)
  californiaInterest : Option (Bool × Nat)
  deriving Repr, DecidableEq, ToJson

def classifiedCurrency (x : ExchangeComputation) : CurrencyResults :=
  let e := x.owner.item
  let derivative := x.instrument == .derivative
  let cash := x.instrument == .currency || x.instrument == .deposit
  let candidate := (x.denominated || x.byReference) && e.is988 && !x.excludedInstrument
  let personal := ReceiptsLaw.personalItem e
  let fund := x.syndicate.any fund988
  let protects := fund || x.syndicate.any CurrencySyndicate.netLossAfterElection
  let deemed := protects && !x.statutory1256 && x.eligibleSpecialContract
  let marked := deemed || (x.statutory1256 &&
    (protects || (x.regulatedOrNonequity && !x.timelyPartnerElection)))
  let capital := derivative && e.electiveContractCapitalAsset && e.electedAndIdentifiedByCutoff &&
    !e.regulationsForbid && !e.straddle1092cDisregard4 && !marked
  let hedge := candidate && !personal && !capital && x.designatedIntegrated && (x.riskOfProperty || x.riskOfBorrowing)
  let mark := candidate && derivative && marked && !hedge && !personal
  let actual := if derivative then x.deliveredValueLessBasisCents.getD x.totalCents else x.totalCents
  let part := if !candidate && !personal then 0 else
     if derivative || (cash && !personal) then actual else currencyPortion actual e.exchangeCents
  let result := {x.owner with
     item := {e with
       nonfunctionalDisposition := cash && x.denominated && e.nonfunctionalDisposition,
       electiveContractCapitalAsset := capital, is988 := candidate && !mark && !hedge,
       exchangeCents := part } }
  { fund := fund
    marketInstead := mark
    allShortTerm := mark && deemed
    integrate := hedge
    integratedValue := if hedge then x.integratedAmountCents else none
    effect := ReceiptsLaw.measureFX result.item
    residualCents := actual-part
    american := ReceiptsLaw.source988 false result
    state := ReceiptsLaw.source988 true result
    reclassifyInterest := x.loan.map (ReceiptsLaw.mark904 false)
    californiaInterest := x.loan.map (ReceiptsLaw.mark904 true) }

def applyClassifiedCurrency (x : ExchangeComputation) := some (classifiedCurrency x)
def currencyReceipt (c : Int) : ExchangeComputation :=
  { owner := ⟨ReceiptsLaw.travel c,.person true none,false⟩, instrument := .currency, totalCents := c }

theorem personal_exchange_cliff :
    (classifiedCurrency (currencyReceipt 20000)).effect.excludedCents = 20000 ∧
    (classifiedCurrency (currencyReceipt 20001)).effect.otherCents = 20001 := by decide +kernel

theorem debt_fx_is_bounded (gain change : Int) (h : gain ≥ 0) :
    0 ≤ currencyPortion gain change ∧ currencyPortion gain change ≤ gain := by
  unfold currencyPortion
  split <;> omega

def fxAssetRows (x : ExchangeComputation) : TradeRows :=
  let v := classifiedCurrency x
  let ok (b : Bool) := traceIf b "Applicable"
  let pay (b : Bool) (n : Nat) := ratioIf b n 100
  let day (t : Option California.Date) := dateIf t.isSome (t.getD ⟨2025,1,1⟩)
  let e := x.owner.item
  let personal := ReceiptsLaw.personalItem e
  let amount (b : Bool) := ratioIf b v.effect.otherCents 100
  let ins (k : CurrencyAsset) := ok (x.instrument == k)
  let home := ReceiptsLaw.here988 x.owner.residence
  let typeCode := match x.owner.residence with | .person _ (some _) => 0 | .person _ none => 1 | .entityOrRegulatedPartner _ => 2 | .booksUnit _ => 3
  let enabled := !personal && v.effect.kind != .external

  List.flatten
    [[[amount (v.effect.kind == .ordinary)],
      [amount (v.effect.kind == .ordinary)],
      [amount (v.effect.kind == .electedCapital)],
      [amount (x.ordinaryAsInterest && v.effect.kind == .ordinary)]],
     List.replicate 3 [traceIf (v.american == .us) "US source", traceIf (v.american == .foreign) "Foreign source"],
     [[ok (typeCode == 0)],
      [ok (typeCode == 2 && home)],
      [ok (typeCode == 2 && !home)],
      [ok (typeCode == 1)],
      [ok (typeCode == 3)],
      [ok (typeCode == 2)],
      [ok (v.reclassifyInterest.any (fun z => z.1))],
      [ok (v.reclassifyInterest.any (fun z => z.1))],
      [cashProjection v.reclassifyInterest (fun z => z.2)],
      [ok (x.loan.any (fun z => z.usOrRelated954AsModified))],
      [ok (x.loan.any (fun z => z.votesOwnedDirectAndIndirectBp ≥ 1000))],
      [ok enabled],
      [amount (enabled && v.effect.otherCents ≥ 0)],
      [amount (enabled && v.effect.otherCents < 0)],
      [amount (enabled && x.instrument == .derivative)],
      [ok enabled],
      [ok enabled],
      [ok x.denominated],
      [ok x.byReference],
      [ok enabled],
      [ins .debt],
      [ins .accrual],
      [ins .derivative],
      [ok x.excludedInstrument]],
     List.replicate 3 [amount (enabled && (x.instrument == .currency || x.instrument == .deposit))],
     [[ins .deposit],
      [ok (v.marketInstead && x.regulatedOrNonequity)]],
     List.replicate 3 [ok x.timelyPartnerElection],
     [[ok (v.fund && v.marketInstead)],
      [ok (v.fund && v.marketInstead)],
      [ok (x.syndicate.any (fun z => z.netLossAfterElection))],
      [ok v.fund],
      [ok (x.syndicate.any (fun z => z.minimumPartners ≥ 20 && z.highestTestedBP ≤ 2000))],
      [ok (x.syndicate.any (fun z => z.tradingOptions))],
      [ok (x.syndicate.any (fun z => 10*z.qualifyingIncome ≥ 9*z.grossAll))],
      [ok (x.syndicate.any (fun z => z.deMinimisCommodities))],
      [ok (x.syndicate.any (fun z => z.electedAsOfStart))],
      [ok (x.syndicate.any (fun z => z.electedAsOfStart))],
      [amount v.allShortTerm],
      [amount v.allShortTerm],
      [ok (x.syndicate.any (fun z => z.noGeneralPartnerOrdinary))],
      [ok (x.syndicate.any (fun z => z.profitIncentive))],
      [ok (x.syndicate.any (fun z => z.taxExemptInterest))]],
     List.replicate 3 [checkIf x.syndicate.isSome "Confirm tested ownership after look-through, related-party grouping and exceptions"],
     [[ok (x.syndicate.any (fun z => z.qualifiedPredecessors))],
      [ok (x.syndicate.any (fun z => z.relief7704e))],
      [checkIf x.syndicate.isSome "Count 988 debt among commodities for the de minimis test"],
      [day x.booked],
      [day (if x.instrument == .debt then x.booked else none)],
      [day (if x.instrument == .accrual then x.booked else none)],
      [day x.settled],
      [ins .debt],
      [ratioIf (enabled && x.deliveredValueLessBasisCents.isSome) v.effect.otherCents 100]],
     List.replicate 3 [ratioIf v.integratedValue.isSome (v.integratedValue.getD 0) 100, checkIf (v.integrate && v.integratedValue.isNone) "Determine integrated treatment before reporting"],
     [[ok x.riskOfProperty],
      [ok x.riskOfBorrowing],
      [ok x.designatedIntegrated],
      [ok personal],
      [ok personal],
      [ok (e.individual && e.nonfunctionalDisposition)],
      [ok personal],
      [pay (v.effect.kind == .personalExclusion) v.effect.excludedCents],
      [ok personal],
      [ok e.business162ExceptTravel],
      [ok e.production212ExceptTax]]]

def exchangeInstrumentCalcRule (k : String) (x : ExchangeComputation) : Option (Resolution CurrencyResults) := do
  guard (["US:988"].contains k)
  let r ← applyClassifiedCurrency x
  return .onlyWhen true r r

theorem exchangeInstrumentCalc_exact (k : String) (x : ExchangeComputation) (r : CurrencyResults) :
    resolve (exchangeInstrumentCalcRule k) x = some r ↔ permits (exchangeInstrumentCalcRule k) x r :=
  prescribed_effect _ _ _

inductive ExchangeInstrumentQuestion where
  | fxAsset (facts : ExchangeComputation)
  deriving Repr, ToJson, FromJson

def exchangeInstrumentPlan : ExchangeInstrumentQuestion → Plan TradeEffect
  | .fxAsset x => ⟨"US:988",fxAssetRows x⟩

abbrev exchangeInstrumentRule := readPlan exchangeInstrumentPlan
theorem exchangeInstrument_cases (k : String) (x : ExchangeInstrumentQuestion) (v : Judgments TradeEffect) :
    resolve (exchangeInstrumentRule k) x = some v ↔ permits (exchangeInstrumentRule k) x v :=
  prescribed_effect _ _ _

end TaxLaw.BusinessCreditsLaw
