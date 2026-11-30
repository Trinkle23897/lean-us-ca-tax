import TaxLaw.FunctionalCurrency
import TaxLaw.CompanyBusinessTests

namespace TaxLaw.CorporateEarningsLaw
open Lean (FromJson ToJson)
open California (Date)
structure UnitCurrency where
  identifiedTrade : Bool
  separateBooks : Bool
  significantAndBooksCurrency : Option String
  primarilyDollars : Bool
  keepsDollarBooks : Bool
  approximatesSeparateTransactions : Bool
  dollarElection : Bool
  consentToRevoke : Bool
  previous : Option String
  effectiveNoSpecialRegulatoryOverride : Bool
  deriving Repr, ToJson, FromJson
def tradingFacts (s : UnitCurrency) : Overseas.TradingUnit :=
  ⟨s.identifiedTrade,s.separateBooks,s.significantAndBooksCurrency,s.primarilyDollars,
    s.keepsDollarBooks || s.approximatesSeparateTransactions,s.dollarElection && !s.consentToRevoke,s.previous⟩
def businessCurrency (s : UnitCurrency) : Option String := do
  let t := tradingFacts s
  guard (s.effectiveNoSpecialRegulatoryOverride &&
    (!t.permittedEffectiveDollarElection || (Overseas.businessUnit t && t.keepsDollarsOrApproximatesSeparateTransactions)))
  let c ← Overseas.functional t
  guard (!c.isEmpty)
  return c
def currencyRows (s : UnitCurrency) : List Finding :=
  let c := businessCurrency s
  let t := tradingFacts s
  let applies := c.isSome && t.permittedEffectiveDollarElection
  let yes := instructionIf
  let name := c.getD ""
  [yes c.isSome name ++ reviewIf c.isNone "Establish the functional currency, accounting and election.",
   yes (Overseas.businessUnit t) "Qualified business unit.",yes (c == some "USD") "USD",
   yes (c.isSome && name != "USD") name,
   yes (s.primarilyDollars && c.isSome) "Activities primarily conducted in dollars.",
   yes applies "Effective dollar election.",yes (applies && s.keepsDollarBooks) "Dollar books.",
   yes (applies && s.approximatesSeparateTransactions) "Separate transaction approximation.",
   yes applies "Continue until consent to revoke.",
   yes (c.isSome && s.previous.any (· != name)) "Apply §481 change-of-accounting-method procedures."]

structure PriceQuote where
  dollars : Nat
  foreignUnits : Nat
  deriving Repr, ToJson, FromJson, DecidableEq
def PriceQuote.usd (p : PriceQuote) (n : Nat) := DRD.ratio p.dollars p.foreignUnits n
def PriceQuote.signedUSD (p : PriceQuote) (n : Int) :=
  Overseas.inDollars ⟨n,p.dollars,p.foreignUnits⟩
def PriceQuote.positive (p : PriceQuote) := p.dollars > 0 && p.foreignUnits > 0
inductive TranslatedProfit where
  | paidDividend | gainAsDividend | investment956 | credit951or1293 | qbuOther
  deriving Repr, ToJson, FromJson, DecidableEq
def relevantRate : TranslatedProfit → Overseas.Quote
  | .paidDividend => Overseas.quote .distribution
  | .gainAsDividend => Overseas.quote .stock1248
  | .investment956 => Overseas.quote .lastDay956
  | .credit951or1293 => Overseas.quote .inclusion951or1293
  | .qbuOther => Overseas.quote .otherUnit
structure ProfitAtRates where
  unit : UnitCurrency
  what : TranslatedProfit
  units : Nat
  spot : PriceQuote
  lastDay : PriceQuote
  foreignYear : PriceQuote
  unitYear : PriceQuote
  includedBasisPreviouslyTaxed : Option Nat := none
  foreignSource : Bool := true
  recordsSpotAverageAndBasisVerified : Bool
  deriving Repr, ToJson, FromJson
def chosenRate (x : ProfitAtRates) :=
  if businessCurrency x.unit == some "USD" then ⟨1,1⟩ else
  match relevantRate x.what with
  | .spotIncomeDay => x.spot
  | .spotLastDay => x.lastDay
  | .corporateYearAverage => x.foreignYear
  | _ => x.unitYear
def translatedProfit (x : ProfitAtRates) : Option (Nat × Option Int) := do
  let currency ← businessCurrency x.unit
  let p := chosenRate x
  guard (p.positive && x.recordsSpotAverageAndBasisVerified &&
    (x.includedBasisPreviouslyTaxed.isNone ||
     (x.what == .paidDividend && (currency != "USD" || x.includedBasisPreviouslyTaxed == some x.units))))
  let value := p.usd x.units
  return (value,x.includedBasisPreviouslyTaxed.map (Overseas.oldTaxedOrdinary value))
def applicableCurrencyRates (x : ProfitAtRates) : List Finding :=
  let r := translatedProfit x
  let p := chosenRate x
  let value := fun k => amountIf (r.isSome && x.what == k) (p.usd x.units)
  let special := instructionIf x.recordsSpotAverageAndBasisVerified
  [instructionIf (Overseas.businessUnit (tradingFacts x.unit)) "Separately recorded trade or business.",
   ratioIf r.isSome p.dollars p.foreignUnits ++ reviewIf r.isNone "Check transaction, functional currency and appropriate rate.",
   value .paidDividend,value .gainAsDividend,value .credit951or1293,value .qbuOther,value .investment956,
   special "Apply prescribed rate and recognition procedures.",
   special "Account for any historical net worth method.",special "Apply remittance loss limitations.",
   special "Address recharacterization for hyperinflationary obligations.",
   special "Apply alternative §905(c) adjustments when prescribed.",
   special "Resolve interunit and related party transfers.",special "Determine averages for the prescribed periods."]
def euroBooks : UnitCurrency := ⟨true,true,some "EUR",false,false,false,false,false,some "EUR",true⟩
def foreignProfitSample (kind : TranslatedProfit) : ProfitAtRates :=
  ⟨euroBooks,kind,10000,⟨111,100⟩,⟨114,100⟩,⟨107,100⟩,⟨109,100⟩,
   if kind == .paidDividend then some 10700 else none,true,true⟩
theorem annual_and_actual_exchange :
    translatedProfit (foreignProfitSample .paidDividend) = some (11100,some 400) ∧
    translatedProfit (foreignProfitSample .investment956) = some (11400,none) ∧
    translatedProfit (foreignProfitSample .credit951or1293) = some (10700,none) ∧
    businessCurrency {euroBooks with dollarElection := true,approximatesSeparateTransactions := true} = some "USD" ∧
    businessCurrency {euroBooks with dollarElection := true} = none := by decide +kernel
end TaxLaw.CorporateEarningsLaw
