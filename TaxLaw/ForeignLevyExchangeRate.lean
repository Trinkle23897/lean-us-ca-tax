import TaxLaw.CurrencyOfQualifiedBusiness

namespace TaxLaw.CorporateEarningsLaw
open Lean (FromJson ToJson)
open California (Date)
structure LevyTranslation where
  profit : ProfitAtRates
  relatedFirst : Date
  relatedEnd : Date
  paidOrAdjusted : Date
  originalPayment : Option Date
  units : Nat
  denomination : String
  ricAccrual : Bool
  accruedTaxes : Bool
  inflationary : Bool
  differentCurrencyElection : Bool
  accrual : PriceQuote
  relatedAverage : PriceQuote
  paid : PriceQuote
  original : PriceQuote
  permittedPeriodAverage : Option PriceQuote
  eligibleDatesAdjustmentsAndQuotesEstablished : Bool
  deriving Repr, ToJson, FromJson
def taxPaymentDate (x : LevyTranslation) := x.originalPayment.getD x.paidOrAdjusted
def paidTooEarly (x : LevyTranslation) := decide ((taxPaymentDate x).stamp < x.relatedFirst.stamp)
def afterTwoYears (x : LevyTranslation) := decide ((taxPaymentDate x).stamp > (Procedure.months x.relatedEnd 24).stamp)
def referenceTaxQuote (x : LevyTranslation) :=
  Overseas.taxQuote ⟨x.ricAccrual,x.accruedTaxes,paidTooEarly x || afterTwoYears x,x.inflationary,
    some x.denomination != businessCurrency x.profit.unit,x.differentCurrencyElection,x.originalPayment.isSome⟩
def taxPrice (x : LevyTranslation) :=
  if x.denomination == "USD" then ⟨1,1⟩ else
  match referenceTaxQuote x with
  | .accrualOfIncome => x.accrual
  | .relatedTaxYearAverage => x.relatedAverage
  | .originalPayment => x.permittedPeriodAverage.getD x.original
  | _ => x.permittedPeriodAverage.getD x.paid
structure DollarTaxAndProfit where
  taxConvention : Overseas.Quote
  dollarTaxAdjustment : Int
  redetermination : Bool
  earnings : Nat
  fxOrdinary : Option Int
  foreignSource : Bool
  deriving Repr, ToJson, DecidableEq
def translateLevy (x : LevyTranslation) : Option DollarTaxAndProfit := do
  let (paid,ordinary) ← translatedProfit x.profit
  let quote := taxPrice x
  guard (x.eligibleDatesAdjustmentsAndQuotesEstablished && x.relatedFirst.valid && x.relatedEnd.valid &&
    x.relatedFirst.stamp ≤ x.relatedEnd.stamp && x.paidOrAdjusted.valid && (taxPaymentDate x).valid &&
    (taxPaymentDate x).stamp ≤ x.paidOrAdjusted.stamp && quote.positive && !x.denomination.isEmpty)
  let refund := x.originalPayment.isSome
  let tax := quote.signedUSD (if refund then -(x.units:Int) else x.units)
  let review := refund || (x.accruedTaxes && afterTwoYears x)
  return ⟨referenceTaxQuote x,tax,review,paid,ordinary,x.profit.foreignSource⟩
def levyTranslationRows (x : LevyTranslation) : List Finding :=
  let r := translateLevy x
  let ok := r.isSome
  let k := referenceTaxQuote x
  let spot := k == .payment || k == .originalPayment
  let elected := ok && x.differentCurrencyElection && some x.denomination != businessCurrency x.profit.unit
  let quote := taxPrice x
  let amount := fun p => balanceIf (ok && p) ((r.map (·.dollarTaxAdjustment)).getD 0)
  let money := businessCurrency x.profit.unit
  let fx := r.bind DollarTaxAndProfit.fxOrdinary
  [amount (k == .relatedTaxYearAverage) ++ reviewIf (!ok) "Reconcile payment, accrual, refund and inclusion dates and rates.",
   amount (paidTooEarly x || afterTwoYears x),dateIf (afterTwoYears x) (taxPaymentDate x),
   dateIf (paidTooEarly x) (taxPaymentDate x),amount x.inflationary,amount elected,
   instructionIf (elected && Overseas.businessUnit (tradingFacts x.profit.unit)) "Permitted QBU election.",
   instructionIf elected "Election persists until consent to revoke.",
   amount (k == .accrualOfIncome),instructionIf (r.any (·.redetermination)) "Review §905(c) adjustments.",
   amount spot,ratioIf (ok && spot) quote.dollars quote.foreignUnits,
   dateIf (ok && spot) (taxPaymentDate x),amount (k == .payment),amount (k == .originalPayment),
   ratioIf (ok && spot && x.permittedPeriodAverage.isSome) quote.dollars quote.foreignUnits,
   amount true,instructionIf money.isSome (money.getD ""),
   countIf ok x.profit.units,optionalAmount (r.map (·.earnings)),
   balanceIf fx.isSome (fx.getD 0) ++
     instructionIf fx.isSome (if x.profit.foreignSource then "Foreign ordinary item." else "Domestic ordinary item."),
   instructionIf fx.isSome "Trace tiered distributions and the original inclusion source."]
def foreignTaxExchange (late : Bool) : LevyTranslation :=
  ⟨foreignProfitSample .paidDividend,⟨2022,1,1⟩,⟨2022,12,31⟩,
   if late then ⟨2025,1,1⟩ else ⟨2024,12,31⟩,none,1000,"EUR",false,true,false,true,
   ⟨108,100⟩,⟨103,100⟩,⟨111,100⟩,⟨105,100⟩,none,true⟩
def refundedElsewhere : LevyTranslation :=
  {foreignTaxExchange true with
    paidOrAdjusted := ⟨2025,7,15⟩,originalPayment := some ⟨2024,2,20⟩,accruedTaxes := false}
theorem late_payment_changes_tax_rate :
    (translateLevy (foreignTaxExchange false)).map (·.dollarTaxAdjustment) = some 1030 ∧
    (translateLevy (foreignTaxExchange true)).map (·.dollarTaxAdjustment) = some 1110 ∧
    (translateLevy refundedElsewhere).map (·.dollarTaxAdjustment) = some (-1050) := by decide +kernel
end TaxLaw.CorporateEarningsLaw
