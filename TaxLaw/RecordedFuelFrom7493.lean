import TaxLaw.SingleRuleBinding
import TaxLaw.FuelEnforcement
import TaxLaw.FuelPermit
import TaxLaw.FuelRecords
import TaxLaw.RegionalFuel
import TaxLaw.TransitBonds
import TaxLaw.TransportAccounts

namespace TaxLaw.SingleDecisionsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

inductive RecordedFuelFrom7493Question where
  | serviceCA7493 («recordAddress» : Bool) («servedAsDeficiency» : Bool)
  | permitCauseCA7505 («noncompliantRuleOrStatute» : Bool) («dueProcedure» : Bool)
  | showCauseCA7507 («noticeAsDeficiency» : Bool) («day» : Date)
  | opportunityCA7508 («surrendered» : Bool) («cause» : Bool) («opportunity» : Bool)
  | remainingStockCA7509 («revoked» : Bool) («canceled» : Bool) («ceased» : Bool) («necessaryForPayment» : Bool) («gallonsPossessedOrOwned» : Nat)
  | restorePermitCA7510 («revoked» : Bool) («arrearsPaid» : Bool) («compliant» : Bool) («feePaid» : Nat) («refundException» : Bool)
  | revokedCA7511 («operatesHere» : Bool) («revoked» : Bool)
  | listAgentsCA7520 («licensingRequired» : Bool)
  | personnelCA8252 («necessary» : Bool)
  | booksCA8253 («officialOrAuthorizedAgent» : Bool) («coveredPerson» : Bool) («forCompliance» : Bool)
  | receiptsCA8301 («listedPerson» : Bool) («failureToKeep» : Bool)
  | inspectionCA8303 («requiredRecord» : Bool) («boardOrRepresentative» : Bool)
  | underOathCA8304 («agencyDemand» : Bool) («licensedListedClass» : Bool)
  | transportCA8352_2 («chapterAllocation» : Bool)
  | appropriationCA8352 («isChapterPurpose» : Bool) («consistentWithBudget» : Bool)
  | reportCostCA8352_9 («transfer» : Nat) («requiredDeterminedCost» : Nat)
  | monthlyCA8353 («day» : Date) («afterOtherPaymentsClosing23» : Nat)
  | advanceCA8359 («cashAdvanceNecessary» : Bool) («requestedDollars» : Nat)
  | expensesCA8360 («appropriation» : Bool) («inStateCourt» : Bool) («chargeUnderPart» : Bool)
  | licenseOffenseCA8403 («actsRequiringLicense» : Bool) («currentLicense» : Bool)
  | definitionsCA8500 («contraryContext» : Bool)
  | regionalRateCA8502 («enacted» : Bool) («regionalFuelSale» : Bool) («aircraft» : Bool) («electionYear» : Nat) («years» : Nat) («saleYear» : Nat) («mills» : Nat) («gallons» : Nat)
  | countyCA8505 («regionNecessaryMargin» : Bool) («onCountyBallot» : Bool)
  | contractCA8506 («audited» : Bool) («actualCost» : Nat) («actualPreparation» : Nat)
  | twoTransfersCA8508 («total» : Nat) («cost» : Nat) («quarterly» : Nat)
  | expenseCA8509 («inPlan» : Bool) («initialImplementation» : Bool) («laterAdmin» : Bool) («spent» : Nat) («annualNet» : Nat)
  | sponsorCA8510 («complies» : Bool) («supplantsExistingDiscretionaryOperationsOrMaintenance» : Bool)
  | oversightCA8511 («periodicPublicReview» : Bool) («citizenOversight» : Bool)
  | amendPlanCA8512 («yes» : Nat) («votes» : Nat) («publicHearings» : Nat) («compliant» : Bool)
  | issuanceCA8515 («yes» : Nat) («votes» : Nat) («issued» : Nat) («proposed» : Nat) («authorized» : Nat)
  | interestCA8517 («rates» : List Nat) («legalMax» : Nat) («firstPeriodMonths» : Nat)
  | earlyRedemptionCA8518 («resolutionPermits» : Bool) («withinTerms» : Bool) («printedOrRecites» : Bool)
  | paymentCA8519 («lawfulUSD» : Bool) («atTreasurerOrDesignatedPlace» : Bool)
  | deliveryCA8522 («cash» : Bool) («bankCredit» : Bool) («elsewhere» : Bool)
  | bondFundCA8523 («accruedAndPremia» : Nat) («otherUnspent» : Nat) («completed» : Bool) («buyBack» : Bool)
  | investmentCA8526 («listedFund» : Bool) («districtInvestment» : Bool) («districtCollateral» : Bool)
  deriving Repr, ToJson, FromJson

def recordedFuelFrom7493Plan : RecordedFuelFrom7493Question → Plan Finding
  | .serviceCA7493 a0 a1 =>
    let d : SourceReading.Decision Bool := FuelSale.service_7493.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"7493",[[predicate d]]⟩
  | .permitCauseCA7505 a0 a1 =>
    let d : SourceReading.Decision Bool := FuelSale.permitCause_7505.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"7505",[[predicate d]]⟩
  | .showCauseCA7507 a0 a1 =>
    let d : SourceReading.Decision (Option Date) := FuelSale.showCause_7507.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"7507",[[optional d]]⟩
  | .opportunityCA7508 a0 a1 a2 =>
    let d : SourceReading.Decision (Bool × Bool) := FuelSale.opportunity_7508.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2))
    ⟨"7508",[[computed d]]⟩
  | .remainingStockCA7509 a0 a1 a2 a3 a4 =>
    let d : SourceReading.Decision Nat := FuelSale.remainingStock_7509.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2,a3,a4))
    ⟨"7509",[alternative d ((a0 || a1 || a2) && a3) (a4) (0) rfl]⟩
  | .restorePermitCA7510 a0 a1 a2 a3 a4 =>
    let d : SourceReading.Decision (Bool × Bool) := FuelSale.restorePermit_7510.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2,a3,a4))
    ⟨"7510",[[computed d]]⟩
  | .revokedCA7511 a0 a1 =>
    let d : SourceReading.Decision Bool := FuelSale.revoked_7511.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"7511",[[predicate d]]⟩
  | .listAgentsCA7520 a0 =>
    let d : SourceReading.Decision String := FuelSale.listAgents_7520.rule.run (SourceReading.Subject.mk (some true) a0)
    ⟨"7520",[[computed d]]⟩
  | .personnelCA8252 a0 =>
    let d : SourceReading.Decision String := FuelSale.personnel_8252.rule.run (SourceReading.Subject.mk (some true) a0)
    ⟨"8252",[[computed d]]⟩
  | .booksCA8253 a0 a1 a2 =>
    let d : SourceReading.Decision Bool := FuelSale.books_8253.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2))
    ⟨"8253",[[predicate d]]⟩
  | .receiptsCA8301 a0 a1 =>
    let d : SourceReading.Decision (Bool × Bool × Nat) := FuelSale.receipts_8301.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"8301",[[computed d]]⟩
  | .inspectionCA8303 a0 a1 =>
    let d : SourceReading.Decision Bool := FuelSale.inspection_8303.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"8303",[[predicate d]]⟩
  | .underOathCA8304 a0 a1 =>
    let d : SourceReading.Decision Bool := FuelSale.underOath_8304.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"8304",[[predicate d]]⟩
  | .transportCA8352_2 a0 =>
    let d : SourceReading.Decision String := FuelSale.transport_8352_2.rule.run (SourceReading.Subject.mk (some true) a0)
    ⟨"8352.2",[[computed d]]⟩
  | .appropriationCA8352 a0 a1 =>
    let d : SourceReading.Decision Bool := FuelSale.appropriation_8352.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"8352",[[predicate d]]⟩
  | .reportCostCA8352_9 a0 a1 =>
    let d : SourceReading.Decision (Nat × Nat) := FuelSale.reportCost_8352_9.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"8352.9",[[computed d]]⟩
  | .monthlyCA8353 a0 a1 =>
    let d : SourceReading.Decision (Nat × Date) := FuelSale.monthly_8353.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"8353",[[computed d]]⟩
  | .advanceCA8359 a0 a1 =>
    let d : SourceReading.Decision Bool := FuelSale.advance_8359.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"8359",[[predicate d]]⟩
  | .expensesCA8360 a0 a1 a2 =>
    let d : SourceReading.Decision Bool := FuelSale.expenses_8360.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2))
    ⟨"8360",[[predicate d]]⟩
  | .licenseOffenseCA8403 a0 a1 =>
    let d : SourceReading.Decision (Option (Nat × Nat × Nat)) := FuelSale.licenseOffense_8403.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"8403",[[optional d]]⟩
  | .definitionsCA8500 a0 =>
    let d : SourceReading.Decision Bool := FuelSale.definitions_8500.rule.run (SourceReading.Subject.mk (some true) a0)
    ⟨"8500",[[predicate d]]⟩
  | .regionalRateCA8502 a0 a1 a2 a3 a4 a5 a6 a7 =>
    let d : SourceReading.Decision (Option Nat) := FuelSale.regionalRate_8502.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2,a3,a4,a5,a6,a7))
    ⟨"8502",[[optional d]]⟩
  | .countyCA8505 a0 a1 =>
    let d : SourceReading.Decision Bool := FuelSale.county_8505.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"8505",[[predicate d]]⟩
  | .contractCA8506 a0 a1 a2 =>
    let d : SourceReading.Decision (Option Nat) := FuelSale.contract_8506.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2))
    ⟨"8506",[[optional d]]⟩
  | .twoTransfersCA8508 a0 a1 a2 =>
    let d : SourceReading.Decision (Nat × Bool) := FuelSale.twoTransfers_8508.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2))
    ⟨"8508",[[computed d]]⟩
  | .expenseCA8509 a0 a1 a2 a3 a4 =>
    let d : SourceReading.Decision Bool := FuelSale.expense_8509.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2,a3,a4))
    ⟨"8509",[[predicate d]]⟩
  | .sponsorCA8510 a0 a1 =>
    let d : SourceReading.Decision Bool := FuelSale.sponsor_8510.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"8510",[[qualified d (a0) a1 rfl]]⟩
  | .oversightCA8511 a0 a1 =>
    let d : SourceReading.Decision Bool := FuelSale.oversight_8511.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"8511",[[predicate d]]⟩
  | .amendPlanCA8512 a0 a1 a2 a3 =>
    let d : SourceReading.Decision Bool := FuelSale.amendPlan_8512.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2,a3))
    ⟨"8512",[[predicate d]]⟩
  | .issuanceCA8515 a0 a1 a2 a3 a4 =>
    let d : SourceReading.Decision Bool := FuelSale.issuance_8515.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2,a3,a4))
    ⟨"8515",[[predicate d]]⟩
  | .interestCA8517 a0 a1 a2 =>
    let d : SourceReading.Decision Bool := FuelSale.interest_8517.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2))
    ⟨"8517",[[predicate d]]⟩
  | .earlyRedemptionCA8518 a0 a1 a2 =>
    let d : SourceReading.Decision Bool := FuelSale.earlyRedemption_8518.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2))
    ⟨"8518",[[predicate d]]⟩
  | .paymentCA8519 a0 a1 =>
    let d : SourceReading.Decision Bool := FuelSale.payment_8519.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"8519",[[predicate d]]⟩
  | .deliveryCA8522 a0 a1 a2 =>
    let d : SourceReading.Decision Bool := FuelSale.delivery_8522.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2))
    ⟨"8522",[[predicate d]]⟩
  | .bondFundCA8523 a0 a1 a2 a3 =>
    let d : SourceReading.Decision (Nat × Nat × Bool) := FuelSale.bondFund_8523.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2,a3))
    ⟨"8523",[[computed d]]⟩
  | .investmentCA8526 a0 a1 a2 =>
    let d : SourceReading.Decision (Bool × Bool) := FuelSale.investment_8526.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2))
    ⟨"8526",[[computed d]]⟩

def recordedFuelFrom7493Rule := readPlan recordedFuelFrom7493Plan
theorem recordedFuelFrom7493_cases (k : String) (x : RecordedFuelFrom7493Question) (v : Judgments Finding) :
    resolve (recordedFuelFrom7493Rule k) x = some v ↔ permits (recordedFuelFrom7493Rule k) x v :=
  prescribed_effect _ _ _
end TaxLaw.SingleDecisionsLaw
