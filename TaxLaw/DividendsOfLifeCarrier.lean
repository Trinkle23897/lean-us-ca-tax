import TaxLaw.LifeAnnualAccounting

namespace TaxLaw.CorporateEarningsLaw
open Lean (ToJson FromJson)

structure PolicyValue where
  priorAdjusted : Nat
  surrender : Nat
  commissions : Nat
  charges : Nat
  premiums : Nat
  excluded72ePayments : Nat
  deriving Repr, FromJson, ToJson
def adjustedPolicyValue (x : PolicyValue) := x.surrender+x.commissions+x.charges
def policyGrowth (x : PolicyValue) :=
  adjustedPolicyValue x + x.excluded72ePayments - (x.priorAdjusted+x.premiums)

inductive StockPayer where
  | otherCompany | life | nonlife
  deriving Repr, DecidableEq, FromJson, ToJson

-- One full dividend and earnings vintage. All other domestic
-- dividends qualify at the ordinary 50% and 65% rates.
structure CarrierStock where
  payer : StockPayer
  earningsBeginYear : Nat
  payerShareBP : Nat
  fullyQualifying243Or245b : Nat
  domesticToForeignButFor1504b3 : Bool := false
  exemptInterest : Nat := 0
  increase264f : PolicyValue := ⟨0,0,0,0,0,0⟩
  nestedNonfullDividends : Nat := 0
  earlierAttribution : Nat := 0
  eligibleOrdinary50 : Nat := 0
  eligibleOrdinary65 : Nat := 0
  earningsAndNominalRatesVerified : Bool
  deriving Repr, FromJson, ToJson

def proratedEarnings (x : CarrierStock) :=
  x.exemptInterest + policyGrowth x.increase264f + x.nestedNonfullDividends
def proratedDividend (x : CarrierStock) :=
  min x.fullyQualifying243Or245b (proratedEarnings x - x.earlierAttribution)
def carrierStockValid (x : CarrierStock) :=
  x.earningsAndNominalRatesVerified && x.earningsBeginYear ≤ 2025 && x.payerShareBP ≤ 10000 &&
    (x.payer != .life || x.earningsBeginYear < 2018 || x.payerShareBP == 7000) &&
    x.earlierAttribution ≤ proratedEarnings x
def subjectToCompanyShare (x : CarrierStock) :=
  if x.payer == .otherCompany && !x.domesticToForeignButFor1504b3 then proratedDividend x else 0
def historicalExcessBP (x : CarrierStock) :=
  if x.payer != .otherCompany && x.earningsBeginYear > 1983 then x.payerShareBP-7000 else 0
def insurerStockReduction (x : CarrierStock) :=
  Insurers.centTax (proratedDividend x) (historicalExcessBP x)
def insurerFullCents (x : CarrierStock) :=
  100*(x.fullyQualifying243Or245b-subjectToCompanyShare x)-insurerStockReduction x
def insurerProratedCents (x : CarrierStock) (ordinary : DRD.Deductions) :=
  (70*(ordinary.large+ordinary.small)+50)/100 + 70*subjectToCompanyShare x

def recentLifeStock : CarrierStock :=
  {payer := .life,earningsBeginYear := 2024,payerShareBP := 7000,fullyQualifying243Or245b := 10000,
   increase264f := ⟨20000,24000,500,1500,3000,1000⟩,earningsAndNominalRatesVerified := true}
theorem payer_year_share_and_cash_value :
    policyGrowth recentLifeStock.increase264f = 4000 ∧
    insurerFullCents recentLifeStock = 1000000 ∧
    insurerFullCents {recentLifeStock with earningsBeginYear := 2016,payerShareBP := 8000} = 960000 ∧
    subjectToCompanyShare {recentLifeStock with payer := .otherCompany} = 4000 := by decide +kernel
theorem recent_life_no_excess (x : CarrierStock) (h : carrierStockValid x)
    (life : x.payer = .life) (recent : 2018 ≤ x.earningsBeginYear) :
    historicalExcessBP x = 0 := by
  have rate : x.payerShareBP = 7000 := by
    simp [carrierStockValid,life,Nat.not_lt.mpr recent] at h
    grind
  simp [historicalExcessBP,rate]

def lifeDividendDetails (x : CarrierStock) (ok : Bool) : List Finding :=
  let amount := amountIf ok
  let v := x.increase264f
  let full := x.fullyQualifying243Or245b
  let reduction := insurerStockReduction x
  let oldShare := ok && x.payer != .otherCompany && x.earningsBeginYear > 1983 && full > 0
  let exceeds := oldShare && x.payerShareBP > 7000
  [instructionIf ok "Classify full dividends after examining the paying company's earnings.",
   amount full,amount (subjectToCompanyShare x),
   instructionIf oldShare "Trace earnings of the insurance company payer after 1983.",
   ratioIf oldShare x.payerShareBP 10000,ratioIf oldShare 7 10,centsIf exceeds reduction,
   centsIf exceeds reduction,amountIf exceeds (proratedDividend x),ratioIf exceeds (historicalExcessBP x) 10000,
   amount (proratedEarnings x),amount (proratedDividend x),
   amount (proratedEarnings x-x.earlierAttribution),
   instructionIf ok "Determine attributed earnings before reduction for chapter 1 tax.",
   centsIf (oldShare && x.payer == .nonlife) reduction,
   instructionIf (ok && x.domesticToForeignButFor1504b3) "Apply subparagraph (A)(i) to this domestic dividend received by a foreign corporation.",
   instructionIf ok "Measure policy growth for §264(f) contracts.",
   amount (policyGrowth v),amount v.premiums,amount v.excluded72ePayments,
   amount (adjustedPolicyValue v),amount v.commissions,amount v.charges]
end TaxLaw.CorporateEarningsLaw
