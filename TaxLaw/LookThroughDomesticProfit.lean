import TaxLaw.SeparateForeignCategories

namespace TaxLaw.CorporateEarningsLaw
open Lean (ToJson FromJson)

inductive ResourcedIncome where
  | subpart951 | current1293 | interest | dividend | gain1248
  deriving Repr, DecidableEq, ToJson, FromJson
structure DomesticProfitShare where
  item : ResourcedIncome
  otherwiseForeign : Nat
  votingByUSPersonsBP : Nat
  valueByUSPersonsBP : Nat
  domesticSpecial861Dividend : Bool
  recipientUSShareholderOr267Related : Bool
  usIncomeAttributable : Nat
  currentEPIncludingSpecifiedInterest : Nat
  usCurrentEPIncludingSpecifiedInterest : Nat
  paidFromCurrentEP : Bool
  payingPool : Markets.Fraction
  treatyCoveredAmount : Nat
  elected : Bool
  allInterveningDividendsTreatyForeign : Bool
  sourceAndAttributionVerified : Bool
  deriving Repr, ToJson, FromJson
def usOwned904 (x : DomesticProfitShare) :=
  x.domesticSpecial861Dividend || max x.votingByUSPersonsBP x.valueByUSPersonsBP ≥ 5000
def limitedDomesticEP (x : DomesticProfitShare) :=
  decide (10*x.usCurrentEPIncludingSpecifiedInterest < x.currentEPIncludingSpecifiedInterest)
def redirectedBeforeTreaty (x : DomesticProfitShare) :=
  if !usOwned904 x then 0 else
  match x.item with
  | .interest =>
    if limitedDomesticEP x || !x.recipientUSShareholderOr267Related then 0 else x.usIncomeAttributable
  | .dividend | .gain1248 =>
    if limitedDomesticEP x && x.paidFromCurrentEP then 0
    else International.weight x.otherwiseForeign x.payingPool
  | .subpart951 | .current1293 => x.usIncomeAttributable
def profitShareReady (x : DomesticProfitShare) :=
  x.sourceAndAttributionVerified && x.payingPool.valid &&
    x.usCurrentEPIncludingSpecifiedInterest ≤ x.currentEPIncludingSpecifiedInterest &&
    x.usIncomeAttributable ≤ x.otherwiseForeign &&
    max x.votingByUSPersonsBP x.valueByUSPersonsBP ≤ 10000 &&
    x.treatyCoveredAmount ≤ redirectedBeforeTreaty x
def resourcedByTreaty (x : DomesticProfitShare) :=
  if x.elected && (x.item != .subpart951 || x.allInterveningDividendsTreatyForeign)
  then x.treatyCoveredAmount else 0
def redirectedAfterTreaty (x : DomesticProfitShare) :=
  redirectedBeforeTreaty x - resourcedByTreaty x
def domesticEarningsRows (x : DomesticProfitShare) : List Finding :=
  let ok := profitShareReady x
  let us := ok && usOwned904 x
  let q := x.item
  let inclusion := q == .subpart951 || q == .current1293
  let interest := q == .interest
  let dividend := q == .dividend || q == .gain1248
  let shifted := fun b => amountIf (us && b) (redirectedAfterTreaty x)
  let t := resourcedByTreaty x
  let tell := instructionIf us
  [shifted true ++ reviewIf (!ok) "Check tax ownership, attributable income, current earnings, dividend pools and treaties.",
   shifted inclusion,shifted (q == .subpart951),shifted (q == .current1293),shifted interest,shifted dividend,
   amountIf (us && inclusion) x.usIncomeAttributable,shifted interest,
   instructionIf (us && interest) "Interest paid by U.S.-owned foreign corporation.",
   instructionIf (us && interest && x.recipientUSShareholderOr267Related) "U.S. shareholder or §267(b) related party.",
   amountIf (us && interest) x.usIncomeAttributable,shifted interest,shifted dividend,
   ratioIf (us && dividend) x.payingPool.owned x.payingPool.total,
   amountIf (us && dividend) x.payingPool.owned,amountIf (us && dividend) x.payingPool.total,
   instructionIf (us && limitedDomesticEP x) "Low U.S. earnings exception for annual interest and dividends out of this year's E&P.",
   amountIf us x.currentEPIncludingSpecifiedInterest,amountIf us x.usCurrentEPIncludingSpecifiedInterest,
   tell "Compute annual E&P before the specified interest deduction.",
   tell "At least 50% U.S. vote or value or deemed U.S. ownership.",
   ratioIf ok x.votingByUSPersonsBP 10000,ratioIf ok x.valueByUSPersonsBP 10000,
   tell "Trace indirect ownership under §§958(a)(2)–(3) and 318(a)(4).",
   shifted (q == .gain1248),tell "Apply before foreign loss rules.",
   instructionIf (us && x.domesticSpecial861Dividend) "Treat payor as U.S.-owned foreign company.",
   amountIf us t,amountIf us (redirectedBeforeTreaty x),amountIf us x.treatyCoveredAmount,
   instructionIf (us && x.elected) "Taxpayer chose treaty benefits.",
   amountIf us t ++ instructionIf (us && t > 0) "Separate credit limitation on this treaty-resourced amount.",
   instructionIf (us && q == .subpart951 && x.allInterveningDividendsTreatyForeign) "Each chain dividend meets the treaty test.",
   tell "Apply implementing regulations.",tell "Trace multi-tier ownership.",
   tell "Check other U.S.-owned corporation interest payments under prescribed rules."]

def annualEPSource (domestic : Nat) : DomesticProfitShare :=
  ⟨.dividend,90000,4999,5000,false,true,0,100000,domestic,true,⟨domestic,100000⟩,0,false,false,true⟩
theorem ten_percent_us_profit_edge :
    redirectedBeforeTreaty (annualEPSource 9999) = 0 ∧ redirectedBeforeTreaty (annualEPSource 10000) = 9000 ∧
    redirectedAfterTreaty {annualEPSource 10000 with elected := true,treatyCoveredAmount := 6500} = 2500 := by
  refine ⟨?_,?_,?_⟩ <;> decide +kernel
end TaxLaw.CorporateEarningsLaw
