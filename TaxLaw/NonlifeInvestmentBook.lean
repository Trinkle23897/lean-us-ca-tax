import TaxLaw.SmallNonlifeElection

namespace TaxLaw.CorporateEarningsLaw
open Lean (ToJson FromJson)

-- All investment adjustments precede the general expense cap. Separate
-- gross proceeds of emergency sales from losses on those same sales.
structure InvestmentSchedule where
  costs : Insurers.Investment
  portfolioIncludingExemptAdjusted : Nat
  agreementsEntered : Nat := 0
  alterationsAndTerminations : Nat := 0
  capitalGainsSubchapterP : Nat := 0
  noninsuranceGrossIncludingPartnerships : Nat := 0
  exclusiveRealtyTaxAndCosts : Nat := 0
  buildingDepreciation : Nat := 0
  otherDepreciation : Nat := 0
  tenantRentalValue : Nat := 0
  entireRentalValueIfMutualOccupies : Option Nat := none
  interestExcludingWhollyExemptCarry : Nat := 0
  capitalLossOrdinarilyAllowed : Nat := 0
  expensesAndLossesPaid : Nat := 0
  paidDistributionsToPolicyholders : Nat := 0
  declaredButUnpaidDividendsCountedUnderBooks : Nat := 0
  netPremiumsExcludingDiscretionaryReturns : Int := 0
  emergencySaleReceipts : Nat := 0
  extraQualifyingLoss : Nat := 0
  allLossesOnCapitalAssets : Nat := 0
  taxableInvestmentExcludingCapital : Nat := 0
  noninsuranceCostExcludingNOL : Nat := 0
  depletion611 : Nat := 0
  regularReasonableAmortization : Bool := true
  adjustmentsAndNoOverlapVerified : Bool
  deriving Repr, ToJson, FromJson
def nongainGross (x : InvestmentSchedule) :=
  x.portfolioIncludingExemptAdjusted+x.agreementsEntered+x.alterationsAndTerminations+
    x.noninsuranceGrossIncludingPartnerships
def emergencyReceiptsLimit (x : InvestmentSchedule) :=
  ((x.expensesAndLossesPaid:Int) + x.paidDistributionsToPolicyholders - nongainGross x -
    x.netPremiumsExcludingDiscretionaryReturns).toNat
def eligibleRentExpense (x : InvestmentSchedule) (amount : Nat) :=
  match x.entireRentalValueIfMutualOccupies with
  | none => amount
  | some total => Insurers.thirdPartyPremises amount x.tenantRentalValue total
def capital1212 (x : InvestmentSchedule) :=
  x.allLossesOnCapitalAssets - (x.capitalGainsSubchapterP + min x.extraQualifyingLoss x.taxableInvestmentExcludingCapital)
def investmentReady (x : InvestmentSchedule) :=
  let i := x.costs
  x.adjustmentsAndNoOverlapVerified && x.portfolioIncludingExemptAdjusted ≥ i.exempt103 &&
    i.grossIncluding103AndOtherBusiness == nongainGross x + x.capitalGainsSubchapterP &&
    x.emergencySaleReceipts ≤ emergencyReceiptsLimit x &&
    x.capitalLossOrdinarilyAllowed+x.extraQualifyingLoss ≤ x.allLossesOnCapitalAssets &&
    !x.entireRentalValueIfMutualOccupies.any (fun t => t == 0 || x.tenantRentalValue > t) &&
    i.permittedOtherDeductions == eligibleRentExpense x x.exclusiveRealtyTaxAndCosts +
      eligibleRentExpense x x.buildingDepreciation + x.otherDepreciation +
      x.interestExcludingWhollyExemptCarry + x.capitalLossOrdinarilyAllowed + x.extraQualifyingLoss +
      x.noninsuranceCostExcludingNOL + x.depletion611
def investmentScheduleRows (x : InvestmentSchedule) : List Finding :=
  let i := x.costs
  let ok := investmentReady x
  let dollars := amountIf ok
  let tell := instructionIf ok
  [insuranceAmount ok ((Insurers.netInvestment i true:Rat)/100) ++
     reviewIf (!ok) "Reconcile investment income, rental values, capital losses and deductions after mutual-company adjustments.",
   dollars i.grossIncluding103AndOtherBusiness,
   dollars (i.grossIncluding103AndOtherBusiness-x.noninsuranceGrossIncludingPartnerships),
   dollars x.portfolioIncludingExemptAdjusted,dollars x.agreementsEntered,dollars x.alterationsAndTerminations,
   dollars x.capitalGainsSubchapterP,dollars x.noninsuranceGrossIncludingPartnerships,
   dollars i.permittedOtherDeductions,dollars i.exempt103,
   centsIf ok (Insurers.useCosts i true) ++ centsIf (ok && i.includesAssignedGeneral) (Insurers.investmentCapCents i),
   dollars (eligibleRentExpense x x.exclusiveRealtyTaxAndCosts),
   dollars (eligibleRentExpense x x.buildingDepreciation + x.otherDepreciation),
   dollars x.interestExcludingWhollyExemptCarry,
   dollars (emergencyReceiptsLimit x) ++ dollars (capital1212 x),
   dollars x.taxableInvestmentExcludingCapital,dollars x.extraQualifyingLoss,
   dollars i.specialDRDAdjusted ++ tell "Measure §246(b) against investment income. Exclude §248.",
   dollars x.noninsuranceCostExcludingNOL,tell "Exclude insurance expenses.",tell "Exclude §172 losses.",
   dollars x.depletion611,ratioIf (ok && x.entireRentalValueIfMutualOccupies.isSome)
     x.tenantRentalValue (x.entireRentalValueIfMutualOccupies.getD 1),
   tell "Adjust interest and the exempt portion for mutual insurer premium amortization and accrued discount.",
   instructionIf (ok && x.regularReasonableAmortization) "Use the reasonable regular method.",
   instructionIf (ok && !x.regularReasonableAmortization) "Use the prescribed method.",
   tell "Bond discount accrual required only for OID.",tell "Deduct each item once.",
   tell "Separate premiums from discretionary returns.",
   balanceIf ok x.netPremiumsExcludingDiscretionaryReturns,
   dollars (x.paidDistributionsToPolicyholders+x.declaredButUnpaidDividendsCountedUnderBooks)]

def pooledInterest : InvestmentSchedule :=
  {costs := (Insurers.propertyExample 2850000).propertyBook.investment,
   portfolioIncludingExemptAdjusted := 100000,adjustmentsAndNoOverlapVerified := true}
def lossPaymentSale : InvestmentSchedule :=
  {pooledInterest with
   costs := {pooledInterest.costs with permittedOtherDeductions := 18000},
   allLossesOnCapitalAssets := 50000,emergencySaleReceipts := 75000,extraQualifyingLoss := 18000,
   expensesAndLossesPaid := 170000,paidDistributionsToPolicyholders := 5000,
   taxableInvestmentExcludingCapital := 73875}
theorem loss_sale_limit_and_carry :
    investmentReady lossPaymentSale = true ∧ capital1212 lossPaymentSale = 32000 ∧
    investmentReady {lossPaymentSale with emergencySaleReceipts := 75001} = false ∧
    Insurers.useCosts pooledInterest.costs true = 1812500 := by
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

deriving instance Repr, ToJson, FromJson for Insurers.Exchange
def reciprocalRows (q : Insurers.Exchange × Nat) : List Finding :=
  let (x,increaseInTaxableIncome) := q
  let reduced := min x.paidOrDue x.allocableAttorneyCosts
  let ok := Insurers.reciprocal x && increaseInTaxableIncome ≤ x.paidOrDue-reduced &&
    x.relevantRefundOrCredit ≤ x.attributableTaxPaid
  [instructionIf ok "Election under §831(a) continues until consented revocation." ++
     reviewIf (!ok && x.currentOrContinuingElection && !x.revocationWithConsent) "Check counsel and the attributable tax and refund.",
   amountIf ok reduced,instructionIf ok "All attorney-in-fact conditions satisfied.",
   instructionIf x.attorneyUnder11 "Subject to §11.",instructionIf x.disclosuresAgreed "Required disclosure consent.",
   instructionIf x.matchedMethod "Use matching methods.",instructionIf x.attorneyCalendarYear "Calendar-year attorney.",
   amountIf ok x.attributableTaxPaid,centsIf ok (Insurers.usCents (100*increaseInTaxableIncome)),
   amountIf (ok && x.relevantRefundOrCredit > 0) x.relevantRefundOrCredit ++
     instructionIf (ok && x.relevantRefundOrCredit > 0) "Recompute the original tax year's reciprocal credit.",
   instructionIf ok "Compute the attorney's own tax independently."]
def attorneyAdjustment : Insurers.Exchange × Nat :=
  (⟨true,true,true,true,true,true,false,300000,185000,24150,2100⟩,115000)
end TaxLaw.CorporateEarningsLaw
