import TaxLaw.StateProcedureRegionalRecordAccessRules
namespace TaxLaw.StateProcedureRegionalRecordAccessLaw
open Lean
open TaxLaw.StateProcedureLaw
open CodeConstructionLaw (Interpretation interpretationOf coveredRows decidePlan)
set_option maxRecDepth 80000
set_option maxHeartbeats 9000000

def regionalRecordAccessCode : RegionalRecordAccessQuestion → Code
  | .ca7056 .. => .ca7056
  | .ca42110 .. => .ca42110

theorem regionalRecordAccess_every_paragraph (x : RegionalRecordAccessQuestion) :
    coveredRows (regionalRecordAccessPlan x) (regionalRecordAccessCode x).words ∧
    consequence ⟨regionalRecordAccessCode x,some true,.regionalRecordAccess x⟩ = .effect (.regionalRecordAccess (decidePlan (regionalRecordAccessPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def salesDataIncidentCode : SalesDataIncidentQuestion → Code
  | .ca7056x5 .. => .ca7056x5

theorem salesDataIncident_every_paragraph (x : SalesDataIncidentQuestion) :
    coveredRows (salesDataIncidentPlan x) (salesDataIncidentCode x).words ∧
    consequence ⟨salesDataIncidentCode x,some true,.salesDataIncident x⟩ = .effect (.salesDataIncident (decidePlan (salesDataIncidentPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def chargeOffsetCode : ChargeOffsetQuestion → Code
  | .ca42106 .. => .ca42106

theorem chargeOffset_every_paragraph (x : ChargeOffsetQuestion) :
    coveredRows (chargeOffsetPlan x) (chargeOffsetCode x).words ∧
    consequence ⟨chargeOffsetCode x,some true,.chargeOffset x⟩ = .effect (.chargeOffset (decidePlan (chargeOffsetPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def fuelOperatorReportsCode : FuelOperatorReportsQuestion → Code
  | .ca60204 .. => .ca60204
  | .ca7652x5 .. => .ca7652x5
  | .ca60204x5 .. => .ca60204x5
  | .ca7652x7 .. => .ca7652x7
  | .ca60204x6 .. => .ca60204x6
  | .ca7652x8 .. => .ca7652x8
  | .ca60107 .. => .ca60107
  | .ca7403x2 .. => .ca7403x2

theorem fuelOperatorReports_every_paragraph (x : FuelOperatorReportsQuestion) :
    coveredRows (fuelOperatorReportsPlan x) (fuelOperatorReportsCode x).words ∧
    consequence ⟨fuelOperatorReportsCode x,some true,.fuelOperatorReports x⟩ = .effect (.fuelOperatorReports (decidePlan (fuelOperatorReportsPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def rackFilesCode : RackFilesQuestion → Code
  | .ca8302 .. => .ca8302
  | .ca60605 .. => .ca60605

theorem rackFiles_every_paragraph (x : RackFilesQuestion) :
    coveredRows (rackFilesPlan x) (rackFilesCode x).words ∧
    consequence ⟨rackFilesCode x,some true,.rackFiles x⟩ = .effect (.rackFiles (decidePlan (rackFilesPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def publicDieselReturnsCode : PublicDieselReturnsQuestion → Code
  | .ca60043 .. => .ca60043
  | .ca60205x5 .. => .ca60205x5

theorem publicDieselReturns_every_paragraph (x : PublicDieselReturnsQuestion) :
    coveredRows (publicDieselReturnsPlan x) (publicDieselReturnsCode x).words ∧
    consequence ⟨publicDieselReturnsCode x,some true,.publicDieselReturns x⟩ = .effect (.publicDieselReturns (decidePlan (publicDieselReturnsPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def dieselVisitsCode : DieselVisitsQuestion → Code
  | .ca60603 .. => .ca60603

theorem dieselVisits_every_paragraph (x : DieselVisitsQuestion) :
    coveredRows (dieselVisitsPlan x) (dieselVisitsCode x).words ∧
    consequence ⟨dieselVisitsCode x,some true,.dieselVisits x⟩ = .effect (.dieselVisits (decidePlan (dieselVisitsPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def badDieselAccountsCode : BadDieselAccountsQuestion → Code
  | .ca60201x3 .. => .ca60201x3

theorem badDieselAccounts_every_paragraph (x : BadDieselAccountsQuestion) :
    coveredRows (badDieselAccountsPlan x) (badDieselAccountsCode x).words ∧
    consequence ⟨badDieselAccountsCode x,some true,.badDieselAccounts x⟩ = .effect (.badDieselAccounts (decidePlan (badDieselAccountsPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def motorDebtOrderCode : MotorDebtOrderQuestion → Code
  | .ca7658x5 .. => .ca7658x5

theorem motorDebtOrder_every_paragraph (x : MotorDebtOrderQuestion) :
    coveredRows (motorDebtOrderPlan x) (motorDebtOrderCode x).words ∧
    consequence ⟨motorDebtOrderCode x,some true,.motorDebtOrder x⟩ = .effect (.motorDebtOrder (decidePlan (motorDebtOrderPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def cigaretteCarrierSalesCode : CigaretteCarrierSalesQuestion → Code
  | .ca30181 .. => .ca30181

theorem cigaretteCarrierSales_every_paragraph (x : CigaretteCarrierSalesQuestion) :
    coveredRows (cigaretteCarrierSalesPlan x) (cigaretteCarrierSalesCode x).words ∧
    consequence ⟨cigaretteCarrierSalesCode x,some true,.cigaretteCarrierSales x⟩ = .effect (.cigaretteCarrierSales (decidePlan (cigaretteCarrierSalesPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def supplierRolesCode : SupplierRolesQuestion → Code
  | .ca7338 .. => .ca7338
  | .ca60033 .. => .ca60033

theorem supplierRoles_every_paragraph (x : SupplierRolesQuestion) :
    coveredRows (supplierRolesPlan x) (supplierRolesCode x).words ∧
    consequence ⟨supplierRolesCode x,some true,.supplierRoles x⟩ = .effect (.supplierRoles (decidePlan (supplierRolesPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def fuelRevocationCode : FuelRevocationQuestion → Code
  | .ca60181 .. => .ca60181
  | .ca7506 .. => .ca7506

theorem fuelRevocation_every_paragraph (x : FuelRevocationQuestion) :
    coveredRows (fuelRevocationPlan x) (fuelRevocationCode x).words ∧
    consequence ⟨fuelRevocationCode x,some true,.fuelRevocation x⟩ = .effect (.fuelRevocation (decidePlan (fuelRevocationPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def combinedFuelPermitsCode : CombinedFuelPermitsQuestion → Code
  | .ca60151 .. => .ca60151
  | .ca60161 .. => .ca60161

theorem combinedFuelPermits_every_paragraph (x : CombinedFuelPermitsQuestion) :
    coveredRows (combinedFuelPermitsPlan x) (combinedFuelPermitsCode x).words ∧
    consequence ⟨combinedFuelPermitsCode x,some true,.combinedFuelPermits x⟩ = .effect (.combinedFuelPermits (decidePlan (combinedFuelPermitsPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def fuelLicenseHearingCode : FuelLicenseHearingQuestion → Code
  | .ca60171 .. => .ca60171
  | .ca7491 .. => .ca7491

theorem fuelLicenseHearing_every_paragraph (x : FuelLicenseHearingQuestion) :
    coveredRows (fuelLicenseHearingPlan x) (fuelLicenseHearingCode x).words ∧
    consequence ⟨fuelLicenseHearingCode x,some true,.fuelLicenseHearing x⟩ = .effect (.fuelLicenseHearing (decidePlan (fuelLicenseHearingPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def initialStockTaxCode : InitialStockTaxQuestion → Code
  | .ca7361 .. => .ca7361
  | .ca60050x1 .. => .ca60050x1
  | .ca7653 .. => .ca7653
  | .ca60201x1 .. => .ca60201x1

theorem initialStockTax_every_paragraph (x : InitialStockTaxQuestion) :
    coveredRows (initialStockTaxPlan x) (initialStockTaxCode x).words ∧
    consequence ⟨initialStockTaxCode x,some true,.initialStockTax x⟩ = .effect (.initialStockTax (decidePlan (initialStockTaxPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def raisedStockTaxCode : RaisedStockTaxQuestion → Code
  | .ca7361x1 .. => .ca7361x1
  | .ca7361x2 .. => .ca7361x2
  | .ca60050x2 .. => .ca60050x2

theorem raisedStockTax_every_paragraph (x : RaisedStockTaxQuestion) :
    coveredRows (raisedStockTaxPlan x) (raisedStockTaxCode x).words ∧
    consequence ⟨raisedStockTaxCode x,some true,.raisedStockTax x⟩ = .effect (.raisedStockTax (decidePlan (raisedStockTaxPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def fuelRefineryMovementsCode : FuelRefineryMovementsQuestion → Code
  | .ca60052 .. => .ca60052
  | .ca7363 .. => .ca7363

theorem fuelRefineryMovements_every_paragraph (x : FuelRefineryMovementsQuestion) :
    coveredRows (fuelRefineryMovementsPlan x) (fuelRefineryMovementsCode x).words ∧
    consequence ⟨fuelRefineryMovementsCode x,some true,.fuelRefineryMovements x⟩ = .effect (.fuelRefineryMovements (decidePlan (fuelRefineryMovementsPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def rackJointTaxCode : RackJointTaxQuestion → Code
  | .ca7370 .. => .ca7370
  | .ca7371 .. => .ca7371
  | .ca60059 .. => .ca60059
  | .ca60060 .. => .ca60060

theorem rackJointTax_every_paragraph (x : RackJointTaxQuestion) :
    coveredRows (rackJointTaxPlan x) (rackJointTaxCode x).words ∧
    consequence ⟨rackJointTaxCode x,some true,.rackJointTax x⟩ = .effect (.rackJointTax (decidePlan (rackJointTaxPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def twoPartyFuelRemittanceCode : TwoPartyFuelRemittanceQuestion → Code
  | .ca7372 .. => .ca7372
  | .ca60063 .. => .ca60063

theorem twoPartyFuelRemittance_every_paragraph (x : TwoPartyFuelRemittanceQuestion) :
    coveredRows (twoPartyFuelRemittancePlan x) (twoPartyFuelRemittanceCode x).words ∧
    consequence ⟨twoPartyFuelRemittanceCode x,some true,.twoPartyFuelRemittance x⟩ = .effect (.twoPartyFuelRemittance (decidePlan (twoPartyFuelRemittancePlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def divertedSupplierFuelCode : DivertedSupplierFuelQuestion → Code
  | .ca7373 .. => .ca7373
  | .ca60064 .. => .ca60064

theorem divertedSupplierFuel_every_paragraph (x : DivertedSupplierFuelQuestion) :
    coveredRows (divertedSupplierFuelPlan x) (divertedSupplierFuelCode x).words ∧
    consequence ⟨divertedSupplierFuelCode x,some true,.divertedSupplierFuel x⟩ = .effect (.divertedSupplierFuel (decidePlan (divertedSupplierFuelPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def dieselCompositionCode : DieselCompositionQuestion → Code
  | .ca60022 .. => .ca60022
  | .ca60023 .. => .ca60023

theorem dieselComposition_every_paragraph (x : DieselCompositionQuestion) :
    coveredRows (dieselCompositionPlan x) (dieselCompositionCode x).words ∧
    consequence ⟨dieselCompositionCode x,some true,.dieselComposition x⟩ = .effect (.dieselComposition (decidePlan (dieselCompositionPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def fuelConveyanceCode : FuelConveyanceQuestion → Code
  | .ca7337 .. => .ca7337
  | .ca60048 .. => .ca60048

theorem fuelConveyance_every_paragraph (x : FuelConveyanceQuestion) :
    coveredRows (fuelConveyancePlan x) (fuelConveyanceCode x).words ∧
    consequence ⟨fuelConveyanceCode x,some true,.fuelConveyance x⟩ = .effect (.fuelConveyance (decidePlan (fuelConveyancePlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def highwayFuelParticipantsCode : HighwayFuelParticipantsQuestion → Code
  | .ca7320 .. => .ca7320
  | .ca60034 .. => .ca60034

theorem highwayFuelParticipants_every_paragraph (x : HighwayFuelParticipantsQuestion) :
    coveredRows (highwayFuelParticipantsPlan x) (highwayFuelParticipantsCode x).words ∧
    consequence ⟨highwayFuelParticipantsCode x,some true,.highwayFuelParticipants x⟩ = .effect (.highwayFuelParticipants (decidePlan (highwayFuelParticipantsPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def highwayBackupTaxCode : HighwayBackupTaxQuestion → Code
  | .ca60058 .. => .ca60058
  | .ca7364 .. => .ca7364

theorem highwayBackupTax_every_paragraph (x : HighwayBackupTaxQuestion) :
    coveredRows (highwayBackupTaxPlan x) (highwayBackupTaxCode x).words ∧
    consequence ⟨highwayBackupTaxCode x,some true,.highwayBackupTax x⟩ = .effect (.highwayBackupTax (decidePlan (highwayBackupTaxPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def fuelTransactionsExemptCode : FuelTransactionsExemptQuestion → Code
  | .ca60100 .. => .ca60100
  | .ca7401 .. => .ca7401

theorem fuelTransactionsExempt_every_paragraph (x : FuelTransactionsExemptQuestion) :
    coveredRows (fuelTransactionsExemptPlan x) (fuelTransactionsExemptCode x).words ∧
    consequence ⟨fuelTransactionsExemptCode x,some true,.fuelTransactionsExempt x⟩ = .effect (.fuelTransactionsExempt (decidePlan (fuelTransactionsExemptPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def motorPurchaseCardsCode : MotorPurchaseCardsQuestion → Code
  | .ca7402 .. => .ca7402
  | .ca7403 .. => .ca7403

theorem motorPurchaseCards_every_paragraph (x : MotorPurchaseCardsQuestion) :
    coveredRows (motorPurchaseCardsPlan x) (motorPurchaseCardsCode x).words ∧
    consequence ⟨motorPurchaseCardsCode x,some true,.motorPurchaseCards x⟩ = .effect (.motorPurchaseCards (decidePlan (motorPurchaseCardsPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def transitOperationsCode : TransitOperationsQuestion → Code
  | .ca60039 .. => .ca60039
  | .ca8101x6 .. => .ca8101x6
  | .ca8655 .. => .ca8655

theorem transitOperations_every_paragraph (x : TransitOperationsQuestion) :
    coveredRows (transitOperationsPlan x) (transitOperationsCode x).words ∧
    consequence ⟨transitOperationsCode x,some true,.transitOperations x⟩ = .effect (.transitOperations (decidePlan (transitOperationsPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def schoolFuelTransferCode : SchoolFuelTransferQuestion → Code
  | .ca8655x5 .. => .ca8655x5

theorem schoolFuelTransfer_every_paragraph (x : SchoolFuelTransferQuestion) :
    coveredRows (schoolFuelTransferPlan x) (schoolFuelTransferCode x).words ∧
    consequence ⟨schoolFuelTransferCode x,some true,.schoolFuelTransfer x⟩ = .effect (.schoolFuelTransfer (decidePlan (schoolFuelTransferPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def dyedHighwayUsageCode : DyedHighwayUsageQuestion → Code
  | .ca60101 .. => .ca60101

theorem dyedHighwayUsage_every_paragraph (x : DyedHighwayUsageQuestion) :
    coveredRows (dyedHighwayUsagePlan x) (dyedHighwayUsageCode x).words ∧
    consequence ⟨dyedHighwayUsageCode x,some true,.dyedHighwayUsage x⟩ = .effect (.dyedHighwayUsage (decidePlan (dyedHighwayUsagePlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def dyeWarningsCode : DyeWarningsQuestion → Code
  | .ca60102 .. => .ca60102

theorem dyeWarnings_every_paragraph (x : DyeWarningsQuestion) :
    coveredRows (dyeWarningsPlan x) (dyeWarningsCode x).words ∧
    consequence ⟨dyeWarningsCode x,some true,.dyeWarnings x⟩ = .effect (.dyeWarnings (decidePlan (dyeWarningsPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def dyePenaltiesCode : DyePenaltiesQuestion → Code
  | .ca60105 .. => .ca60105

theorem dyePenalties_every_paragraph (x : DyePenaltiesQuestion) :
    coveredRows (dyePenaltiesPlan x) (dyePenaltiesCode x).words ∧
    consequence ⟨dyePenaltiesCode x,some true,.dyePenalties x⟩ = .effect (.dyePenalties (decidePlan (dyePenaltiesPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def falseFuelExemptionCode : FalseFuelExemptionQuestion → Code
  | .ca60106x3 .. => .ca60106x3
  | .ca7405 .. => .ca7405
  | .ca60503x2 .. => .ca60503x2

theorem falseFuelExemption_every_paragraph (x : FalseFuelExemptionQuestion) :
    coveredRows (falseFuelExemptionPlan x) (falseFuelExemptionCode x).words ∧
    consequence ⟨falseFuelExemptionCode x,some true,.falseFuelExemption x⟩ = .effect (.falseFuelExemption (decidePlan (falseFuelExemptionPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def unlicensedFuelTaxCode : UnlicensedFuelTaxQuestion → Code
  | .ca7726 .. => .ca7726
  | .ca60361 .. => .ca60361

theorem unlicensedFuelTax_every_paragraph (x : UnlicensedFuelTaxQuestion) :
    coveredRows (unlicensedFuelTaxPlan x) (unlicensedFuelTaxCode x).words ∧
    consequence ⟨unlicensedFuelTaxCode x,some true,.unlicensedFuelTax x⟩ = .effect (.unlicensedFuelTax (decidePlan (unlicensedFuelTaxPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def fuelPenaltyContestCode : FuelPenaltyContestQuestion → Code
  | .ca7727 .. => .ca7727
  | .ca60361x5 .. => .ca60361x5

theorem fuelPenaltyContest_every_paragraph (x : FuelPenaltyContestQuestion) :
    coveredRows (fuelPenaltyContestPlan x) (fuelPenaltyContestCode x).words ∧
    consequence ⟨fuelPenaltyContestCode x,some true,.fuelPenaltyContest x⟩ = .effect (.fuelPenaltyContest (decidePlan (fuelPenaltyContestPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def divertedFuelOffenseCode : DivertedFuelOffenseQuestion → Code
  | .ca8401 .. => .ca8401
  | .ca60701 .. => .ca60701
  | .ca60702 .. => .ca60702

theorem divertedFuelOffense_every_paragraph (x : DivertedFuelOffenseQuestion) :
    coveredRows (divertedFuelOffensePlan x) (divertedFuelOffenseCode x).words ∧
    consequence ⟨divertedFuelOffenseCode x,some true,.divertedFuelOffense x⟩ = .effect (.divertedFuelOffense (decidePlan (divertedFuelOffensePlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def falseFilingOffensesCode : FalseFilingOffensesQuestion → Code
  | .ca8404 .. => .ca8404
  | .ca60705 .. => .ca60705
  | .ca7152 .. => .ca7152

theorem falseFilingOffenses_every_paragraph (x : FalseFilingOffensesQuestion) :
    coveredRows (falseFilingOffensesPlan x) (falseFilingOffensesCode x).words ∧
    consequence ⟨falseFilingOffensesCode x,some true,.falseFilingOffenses x⟩ = .effect (.falseFilingOffenses (decidePlan (falseFilingOffensesPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def ordinaryMotorViolationCode : OrdinaryMotorViolationQuestion → Code
  | .ca8402 .. => .ca8402

theorem ordinaryMotorViolation_every_paragraph (x : OrdinaryMotorViolationQuestion) :
    coveredRows (ordinaryMotorViolationPlan x) (ordinaryMotorViolationCode x).words ∧
    consequence ⟨ordinaryMotorViolationCode x,some true,.ordinaryMotorViolation x⟩ = .effect (.ordinaryMotorViolation (decidePlan (ordinaryMotorViolationPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def stateFuelRatesCode : StateFuelRatesQuestion → Code
  | .ca7360 .. => .ca7360
  | .ca60050 .. => .ca60050

theorem stateFuelRates_every_paragraph (x : StateFuelRatesQuestion) :
    coveredRows (stateFuelRatesPlan x) (stateFuelRatesCode x).words ∧
    consequence ⟨stateFuelRatesCode x,some true,.stateFuelRates x⟩ = .effect (.stateFuelRates (decidePlan (stateFuelRatesPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def interstateDieselAccountsCode : InterstateDieselAccountsQuestion → Code
  | .ca60115 .. => .ca60115
  | .ca60202 .. => .ca60202

theorem interstateDieselAccounts_every_paragraph (x : InterstateDieselAccountsQuestion) :
    coveredRows (interstateDieselAccountsPlan x) (interstateDieselAccountsCode x).words ∧
    consequence ⟨interstateDieselAccountsCode x,some true,.interstateDieselAccounts x⟩ = .effect (.interstateDieselAccounts (decidePlan (interstateDieselAccountsPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def dieselPriceSeriesCode : DieselPriceSeriesQuestion → Code
  | .ca60116 .. => .ca60116

theorem dieselPriceSeries_every_paragraph (x : DieselPriceSeriesQuestion) :
    coveredRows (dieselPriceSeriesPlan x) (dieselPriceSeriesCode x).words ∧
    consequence ⟨dieselPriceSeriesCode x,some true,.dieselPriceSeries x⟩ = .effect (.dieselPriceSeries (decidePlan (dieselPriceSeriesPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def fuelFourDayEntryCode : FuelFourDayEntryQuestion → Code
  | .ca60122 .. => .ca60122
  | .ca8708 .. => .ca8708

theorem fuelFourDayEntry_every_paragraph (x : FuelFourDayEntryQuestion) :
    coveredRows (fuelFourDayEntryPlan x) (fuelFourDayEntryCode x).words ∧
    consequence ⟨fuelFourDayEntryCode x,some true,.fuelFourDayEntry x⟩ = .effect (.fuelFourDayEntry (decidePlan (fuelFourDayEntryPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def reciprocalFuelAgreementsCode : ReciprocalFuelAgreementsQuestion → Code
  | .ca9401 .. => .ca9401

theorem reciprocalFuelAgreements_every_paragraph (x : ReciprocalFuelAgreementsQuestion) :
    coveredRows (reciprocalFuelAgreementsPlan x) (reciprocalFuelAgreementsCode x).words ∧
    consequence ⟨reciprocalFuelAgreementsCode x,some true,.reciprocalFuelAgreements x⟩ = .effect (.reciprocalFuelAgreements (decidePlan (reciprocalFuelAgreementsPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def iftaFuelPowersCode : IftaFuelPowersQuestion → Code
  | .ca9407 .. => .ca9407

theorem iftaFuelPowers_every_paragraph (x : IftaFuelPowersQuestion) :
    coveredRows (iftaFuelPowersPlan x) (iftaFuelPowersCode x).words ∧
    consequence ⟨iftaFuelPowersCode x,some true,.iftaFuelPowers x⟩ = .effect (.iftaFuelPowers (decidePlan (iftaFuelPowersPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def iftaFuelDecalsCode : IftaFuelDecalsQuestion → Code
  | .ca9420 .. => .ca9420

theorem iftaFuelDecals_every_paragraph (x : IftaFuelDecalsQuestion) :
    coveredRows (iftaFuelDecalsPlan x) (iftaFuelDecalsCode x).words ∧
    consequence ⟨iftaFuelDecalsCode x,some true,.iftaFuelDecals x⟩ = .effect (.iftaFuelDecals (decidePlan (iftaFuelDecalsPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def iftaInformationCode : IftaInformationQuestion → Code
  | .ca9430 .. => .ca9430

theorem iftaInformation_every_paragraph (x : IftaInformationQuestion) :
    coveredRows (iftaInformationPlan x) (iftaInformationCode x).words ∧
    consequence ⟨iftaInformationCode x,some true,.iftaInformation x⟩ = .effect (.iftaInformation (decidePlan (iftaInformationPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def alternativeFuelAnnualCode : AlternativeFuelAnnualQuestion → Code
  | .ca8651x7 .. => .ca8651x7

theorem alternativeFuelAnnual_every_paragraph (x : AlternativeFuelAnnualQuestion) :
    coveredRows (alternativeFuelAnnualPlan x) (alternativeFuelAnnualCode x).words ∧
    consequence ⟨alternativeFuelAnnualCode x,some true,.alternativeFuelAnnual x⟩ = .effect (.alternativeFuelAnnual (decidePlan (alternativeFuelAnnualPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def coveredUseFuelsCode : CoveredUseFuelsQuestion → Code
  | .ca8604 .. => .ca8604
  | .ca8657 .. => .ca8657

theorem coveredUseFuels_every_paragraph (x : CoveredUseFuelsQuestion) :
    coveredRows (coveredUseFuelsPlan x) (coveredUseFuelsCode x).words ∧
    consequence ⟨coveredUseFuelsCode x,some true,.coveredUseFuels x⟩ = .effect (.coveredUseFuels (decidePlan (coveredUseFuelsPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def alternativeRoadsCode : AlternativeRoadsQuestion → Code
  | .ca8605 .. => .ca8605

theorem alternativeRoads_every_paragraph (x : AlternativeRoadsQuestion) :
    coveredRows (alternativeRoadsPlan x) (alternativeRoadsCode x).words ∧
    consequence ⟨alternativeRoadsCode x,some true,.alternativeRoads x⟩ = .effect (.alternativeRoads (decidePlan (alternativeRoadsPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def farmConstructionUseCode : FarmConstructionUseQuestion → Code
  | .ca8652 .. => .ca8652

theorem farmConstructionUse_every_paragraph (x : FarmConstructionUseQuestion) :
    coveredRows (farmConstructionUsePlan x) (farmConstructionUseCode x).words ∧
    consequence ⟨farmConstructionUseCode x,some true,.farmConstructionUse x⟩ = .effect (.farmConstructionUse (decidePlan (farmConstructionUsePlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def federalRoadFuelCode : FederalRoadFuelQuestion → Code
  | .ca8654 .. => .ca8654

theorem federalRoadFuel_every_paragraph (x : FederalRoadFuelQuestion) :
    coveredRows (federalRoadFuelPlan x) (federalRoadFuelCode x).words ∧
    consequence ⟨federalRoadFuelCode x,some true,.federalRoadFuel x⟩ = .effect (.federalRoadFuel (decidePlan (federalRoadFuelPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def aircraftJetUsersCode : AircraftJetUsersQuestion → Code
  | .ca7389 .. => .ca7389

theorem aircraftJetUsers_every_paragraph (x : AircraftJetUsersQuestion) :
    coveredRows (aircraftJetUsersPlan x) (aircraftJetUsersCode x).words ∧
    consequence ⟨aircraftJetUsersCode x,some true,.aircraftJetUsers x⟩ = .effect (.aircraftJetUsers (decidePlan (aircraftJetUsersPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def generalUseFuelCode : GeneralUseFuelQuestion → Code
  | .ca8651 .. => .ca8651

theorem generalUseFuel_every_paragraph (x : GeneralUseFuelQuestion) :
    coveredRows (generalUseFuelPlan x) (generalUseFuelCode x).words ∧
    consequence ⟨generalUseFuelCode x,some true,.generalUseFuel x⟩ = .effect (.generalUseFuel (decidePlan (generalUseFuelPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def specificUseFuelCode : SpecificUseFuelQuestion → Code
  | .ca8651x4 .. => .ca8651x4
  | .ca8651x5 .. => .ca8651x5
  | .ca8651x6 .. => .ca8651x6
  | .ca8651x8 .. => .ca8651x8
  | .ca8651x9 .. => .ca8651x9

theorem specificUseFuel_every_paragraph (x : SpecificUseFuelQuestion) :
    coveredRows (specificUseFuelPlan x) (specificUseFuelCode x).words ∧
    consequence ⟨specificUseFuelCode x,some true,.specificUseFuel x⟩ = .effect (.specificUseFuel (decidePlan (specificUseFuelPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def useFuelQuarterlyCode : UseFuelQuarterlyQuestion → Code
  | .ca8608 .. => .ca8608
  | .ca8752 .. => .ca8752

theorem useFuelQuarterly_every_paragraph (x : UseFuelQuarterlyQuestion) :
    coveredRows (useFuelQuarterlyPlan x) (useFuelQuarterlyCode x).words ∧
    consequence ⟨useFuelQuarterlyCode x,some true,.useFuelQuarterly x⟩ = .effect (.useFuelQuarterly (decidePlan (useFuelQuarterlyPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def vendorUseCollectionsCode : VendorUseCollectionsQuestion → Code
  | .ca8610 .. => .ca8610
  | .ca8732 .. => .ca8732

theorem vendorUseCollections_every_paragraph (x : VendorUseCollectionsQuestion) :
    coveredRows (vendorUseCollectionsPlan x) (vendorUseCollectionsCode x).words ∧
    consequence ⟨vendorUseCollectionsCode x,some true,.vendorUseCollections x⟩ = .effect (.vendorUseCollections (decidePlan (vendorUseCollectionsPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def publicFuelTransferCode : PublicFuelTransferQuestion → Code
  | .ca8732x1 .. => .ca8732x1

theorem publicFuelTransfer_every_paragraph (x : PublicFuelTransferQuestion) :
    coveredRows (publicFuelTransferPlan x) (publicFuelTransferCode x).words ∧
    consequence ⟨publicFuelTransferCode x,some true,.publicFuelTransfer x⟩ = .effect (.publicFuelTransfer (decidePlan (publicFuelTransferPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def formerFuelVendorCode : FormerFuelVendorQuestion → Code
  | .ca8716 .. => .ca8716

theorem formerFuelVendor_every_paragraph (x : FormerFuelVendorQuestion) :
    coveredRows (formerFuelVendorPlan x) (formerFuelVendorCode x).words ∧
    consequence ⟨formerFuelVendorCode x,some true,.formerFuelVendor x⟩ = .effect (.formerFuelVendor (decidePlan (formerFuelVendorPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def useRefundFundCode : UseRefundFundQuestion → Code
  | .ca9302 .. => .ca9302

theorem useRefundFund_every_paragraph (x : UseRefundFundQuestion) :
    coveredRows (useRefundFundPlan x) (useRefundFundCode x).words ∧
    consequence ⟨useRefundFundCode x,some true,.useRefundFund x⟩ = .effect (.useRefundFund (decidePlan (useRefundFundPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def pteEntityDefinitionCode : PteEntityDefinitionQuestion → Code
  | .ca19902 .. => .ca19902
  | .ca19912 .. => .ca19912

theorem pteEntityDefinition_every_paragraph (x : PteEntityDefinitionQuestion) :
    coveredRows (pteEntityDefinitionPlan x) (pteEntityDefinitionCode x).words ∧
    consequence ⟨pteEntityDefinitionCode x,some true,.pteEntityDefinition x⟩ = .effect (.pteEntityDefinition (decidePlan (pteEntityDefinitionPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def pteElectiveIncomeCode : PteElectiveIncomeQuestion → Code
  | .ca19900 .. => .ca19900
  | .ca19910 .. => .ca19910

theorem pteElectiveIncome_every_paragraph (x : PteElectiveIncomeQuestion) :
    coveredRows (pteElectiveIncomePlan x) (pteElectiveIncomeCode x).words ∧
    consequence ⟨pteElectiveIncomeCode x,some true,.pteElectiveIncome x⟩ = .effect (.pteElectiveIncome (decidePlan (pteElectiveIncomePlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def pteEntityInstallmentsCode : PteEntityInstallmentsQuestion → Code
  | .ca19904 .. => .ca19904
  | .ca19914 .. => .ca19914

theorem pteEntityInstallments_every_paragraph (x : PteEntityInstallmentsQuestion) :
    coveredRows (pteEntityInstallmentsPlan x) (pteEntityInstallmentsCode x).words ∧
    consequence ⟨pteEntityInstallmentsCode x,some true,.pteEntityInstallments x⟩ = .effect (.pteEntityInstallments (decidePlan (pteEntityInstallmentsPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def pteStatutoryWindowsCode : PteStatutoryWindowsQuestion → Code
  | .ca19906 .. => .ca19906
  | .ca19916 .. => .ca19916

theorem pteStatutoryWindows_every_paragraph (x : PteStatutoryWindowsQuestion) :
    coveredRows (pteStatutoryWindowsPlan x) (pteStatutoryWindowsCode x).words ∧
    consequence ⟨pteStatutoryWindowsCode x,some true,.pteStatutoryWindows x⟩ = .effect (.pteStatutoryWindows (decidePlan (pteStatutoryWindowsPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def dmvReferredChargesCode : DmvReferredChargesQuestion → Code
  | .ca10878 .. => .ca10878

theorem dmvReferredCharges_every_paragraph (x : DmvReferredChargesQuestion) :
    coveredRows (dmvReferredChargesPlan x) (dmvReferredChargesCode x).words ∧
    consequence ⟨dmvReferredChargesCode x,some true,.dmvReferredCharges x⟩ = .effect (.dmvReferredCharges (decidePlan (dmvReferredChargesPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def criminalCourtReferralsCode : CriminalCourtReferralsQuestion → Code
  | .ca19280 .. => .ca19280

theorem criminalCourtReferrals_every_paragraph (x : CriminalCourtReferralsQuestion) :
    coveredRows (criminalCourtReferralsPlan x) (criminalCourtReferralsCode x).words ∧
    consequence ⟨criminalCourtReferralsCode x,some true,.criminalCourtReferrals x⟩ = .effect (.criminalCourtReferrals (decidePlan (criminalCourtReferralsPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def contract : (c : Code) → Interpretation library c
  | .ca7056 => interpretationOf library regionalRecordAccessCode regionalRecordAccessPlan
      .regionalRecordAccess .regionalRecordAccess regionalRecordAccess_every_paragraph (.ca7056 (localRecordExample true))
  | .ca42110 => interpretationOf library regionalRecordAccessCode regionalRecordAccessPlan
      .regionalRecordAccess .regionalRecordAccess regionalRecordAccess_every_paragraph (.ca42110 (localRecordExample false))
  | .ca7056x5 => interpretationOf library salesDataIncidentCode salesDataIncidentPlan
      .salesDataIncident .salesDataIncident salesDataIncident_every_paragraph (.ca7056x5 salesIncidentExample)
  | .ca42106 => interpretationOf library chargeOffsetCode chargeOffsetPlan
      .chargeOffset .chargeOffset chargeOffset_every_paragraph (.ca42106 chargeOffsetCase)
  | .ca60204 => interpretationOf library fuelOperatorReportsCode fuelOperatorReportsPlan
      .fuelOperatorReports .fuelOperatorReports fuelOperatorReports_every_paragraph (.ca60204 (transportReportExample "60204"))
  | .ca7652x5 => interpretationOf library fuelOperatorReportsCode fuelOperatorReportsPlan
      .fuelOperatorReports .fuelOperatorReports fuelOperatorReports_every_paragraph (.ca7652x5 (transportReportExample "7652.5"))
  | .ca60204x5 => interpretationOf library fuelOperatorReportsCode fuelOperatorReportsPlan
      .fuelOperatorReports .fuelOperatorReports fuelOperatorReports_every_paragraph (.ca60204x5 (transportReportExample "60204.5"))
  | .ca7652x7 => interpretationOf library fuelOperatorReportsCode fuelOperatorReportsPlan
      .fuelOperatorReports .fuelOperatorReports fuelOperatorReports_every_paragraph (.ca7652x7 (transportReportExample "7652.7"))
  | .ca60204x6 => interpretationOf library fuelOperatorReportsCode fuelOperatorReportsPlan
      .fuelOperatorReports .fuelOperatorReports fuelOperatorReports_every_paragraph (.ca60204x6 (transportReportExample "60204.6"))
  | .ca7652x8 => interpretationOf library fuelOperatorReportsCode fuelOperatorReportsPlan
      .fuelOperatorReports .fuelOperatorReports fuelOperatorReports_every_paragraph (.ca7652x8 (transportReportExample "7652.8"))
  | .ca60107 => interpretationOf library fuelOperatorReportsCode fuelOperatorReportsPlan
      .fuelOperatorReports .fuelOperatorReports fuelOperatorReports_every_paragraph (.ca60107 (transportReportExample "60107"))
  | .ca7403x2 => interpretationOf library fuelOperatorReportsCode fuelOperatorReportsPlan
      .fuelOperatorReports .fuelOperatorReports fuelOperatorReports_every_paragraph (.ca7403x2 (transportReportExample "7403.2"))
  | .ca8302 => interpretationOf library rackFilesCode rackFilesPlan
      .rackFiles .rackFiles rackFiles_every_paragraph (.ca8302 (removalExample false))
  | .ca60605 => interpretationOf library rackFilesCode rackFilesPlan
      .rackFiles .rackFiles rackFiles_every_paragraph (.ca60605 (removalExample true))
  | .ca60043 => interpretationOf library publicDieselReturnsCode publicDieselReturnsPlan
      .publicDieselReturns .publicDieselReturns publicDieselReturns_every_paragraph (.ca60043 governmentFuelExample)
  | .ca60205x5 => interpretationOf library publicDieselReturnsCode publicDieselReturnsPlan
      .publicDieselReturns .publicDieselReturns publicDieselReturns_every_paragraph (.ca60205x5 governmentFuelExample)
  | .ca60603 => interpretationOf library dieselVisitsCode dieselVisitsPlan
      .dieselVisits .dieselVisits dieselVisits_every_paragraph (.ca60603 dieselInspectionExample)
  | .ca60201x3 => interpretationOf library badDieselAccountsCode badDieselAccountsPlan
      .badDieselAccounts .badDieselAccounts badDieselAccounts_every_paragraph (.ca60201x3 dieselDebtCase)
  | .ca7658x5 => interpretationOf library motorDebtOrderCode motorDebtOrderPlan
      .motorDebtOrder .motorDebtOrder motorDebtOrder_every_paragraph (.ca7658x5 (10000,⟨8000,2000,1000⟩))
  | .ca30181 => interpretationOf library cigaretteCarrierSalesCode cigaretteCarrierSalesPlan
      .cigaretteCarrierSales .cigaretteCarrierSales cigaretteCarrierSales_every_paragraph (.ca30181 tobaccoPaymentCase)
  | .ca7338 => interpretationOf library supplierRolesCode supplierRolesPlan
      .supplierRoles .supplierRoles supplierRoles_every_paragraph (.ca7338 terminalEnterprise)
  | .ca60033 => interpretationOf library supplierRolesCode supplierRolesPlan
      .supplierRoles .supplierRoles supplierRoles_every_paragraph (.ca60033 terminalEnterprise)
  | .ca60181 => interpretationOf library fuelRevocationCode fuelRevocationPlan
      .fuelRevocation .fuelRevocation fuelRevocation_every_paragraph (.ca60181 (expiredActivityExample true))
  | .ca7506 => interpretationOf library fuelRevocationCode fuelRevocationPlan
      .fuelRevocation .fuelRevocation fuelRevocation_every_paragraph (.ca7506 (expiredActivityExample false))
  | .ca60151 => interpretationOf library combinedFuelPermitsCode combinedFuelPermitsPlan
      .combinedFuelPermits .combinedFuelPermits combinedFuelPermits_every_paragraph (.ca60151 vendorLicenseExample)
  | .ca60161 => interpretationOf library combinedFuelPermitsCode combinedFuelPermitsPlan
      .combinedFuelPermits .combinedFuelPermits combinedFuelPermits_every_paragraph (.ca60161 vendorLicenseExample)
  | .ca60171 => interpretationOf library fuelLicenseHearingCode fuelLicenseHearingPlan
      .fuelLicenseHearing .fuelLicenseHearing fuelLicenseHearing_every_paragraph (.ca60171 refusalCase)
  | .ca7491 => interpretationOf library fuelLicenseHearingCode fuelLicenseHearingPlan
      .fuelLicenseHearing .fuelLicenseHearing fuelLicenseHearing_every_paragraph (.ca7491 refusalCase)
  | .ca7361 => interpretationOf library initialStockTaxCode initialStockTaxPlan
      .initialStockTax .initialStockTax initialStockTax_every_paragraph (.ca7361 (inventoryExample false true (originalStockDate false) 1200000))
  | .ca60050x1 => interpretationOf library initialStockTaxCode initialStockTaxPlan
      .initialStockTax .initialStockTax initialStockTax_every_paragraph (.ca60050x1 (inventoryExample true true (originalStockDate true) 1200000))
  | .ca7653 => interpretationOf library initialStockTaxCode initialStockTaxPlan
      .initialStockTax .initialStockTax initialStockTax_every_paragraph (.ca7653 (inventoryExample false true (originalStockDate false) 1200000))
  | .ca60201x1 => interpretationOf library initialStockTaxCode initialStockTaxPlan
      .initialStockTax .initialStockTax initialStockTax_every_paragraph (.ca60201x1 (inventoryExample true true (originalStockDate true) 1200000))
  | .ca7361x1 => interpretationOf library raisedStockTaxCode raisedStockTaxPlan
      .raisedStockTax .raisedStockTax raisedStockTax_every_paragraph (.ca7361x1 (inventoryExample false false (raisedStockDate "7361.1") 1200000))
  | .ca7361x2 => interpretationOf library raisedStockTaxCode raisedStockTaxPlan
      .raisedStockTax .raisedStockTax raisedStockTax_every_paragraph (.ca7361x2 (inventoryExample false false (raisedStockDate "7361.2") 1200000))
  | .ca60050x2 => interpretationOf library raisedStockTaxCode raisedStockTaxPlan
      .raisedStockTax .raisedStockTax raisedStockTax_every_paragraph (.ca60050x2 (inventoryExample true false (raisedStockDate "60050.2") 1200000))
  | .ca60052 => interpretationOf library fuelRefineryMovementsCode fuelRefineryMovementsPlan
      .fuelRefineryMovements .fuelRefineryMovements fuelRefineryMovements_every_paragraph (.ca60052 (taxedMoveExample true))
  | .ca7363 => interpretationOf library fuelRefineryMovementsCode fuelRefineryMovementsPlan
      .fuelRefineryMovements .fuelRefineryMovements fuelRefineryMovements_every_paragraph (.ca7363 (taxedMoveExample false))
  | .ca7370 => interpretationOf library rackJointTaxCode rackJointTaxPlan
      .rackJointTax .rackJointTax rackJointTax_every_paragraph (.ca7370 (terminalTaxExample false false))
  | .ca7371 => interpretationOf library rackJointTaxCode rackJointTaxPlan
      .rackJointTax .rackJointTax rackJointTax_every_paragraph (.ca7371 (terminalTaxExample false true))
  | .ca60059 => interpretationOf library rackJointTaxCode rackJointTaxPlan
      .rackJointTax .rackJointTax rackJointTax_every_paragraph (.ca60059 (terminalTaxExample true false))
  | .ca60060 => interpretationOf library rackJointTaxCode rackJointTaxPlan
      .rackJointTax .rackJointTax rackJointTax_every_paragraph (.ca60060 (terminalTaxExample true true))
  | .ca7372 => interpretationOf library twoPartyFuelRemittanceCode twoPartyFuelRemittancePlan
      .twoPartyFuelRemittance .twoPartyFuelRemittance twoPartyFuelRemittance_every_paragraph (.ca7372 exchangePayCase)
  | .ca60063 => interpretationOf library twoPartyFuelRemittanceCode twoPartyFuelRemittancePlan
      .twoPartyFuelRemittance .twoPartyFuelRemittance twoPartyFuelRemittance_every_paragraph (.ca60063 exchangePayCase)
  | .ca7373 => interpretationOf library divertedSupplierFuelCode divertedSupplierFuelPlan
      .divertedSupplierFuel .divertedSupplierFuel divertedSupplierFuel_every_paragraph (.ca7373 lostInventoryCase)
  | .ca60064 => interpretationOf library divertedSupplierFuelCode divertedSupplierFuelPlan
      .divertedSupplierFuel .divertedSupplierFuel divertedSupplierFuel_every_paragraph (.ca60064 lostInventoryCase)
  | .ca60022 => interpretationOf library dieselCompositionCode dieselCompositionPlan
      .dieselComposition .dieselComposition dieselComposition_every_paragraph (.ca60022 (dieselDefinitionCase false))
  | .ca60023 => interpretationOf library dieselCompositionCode dieselCompositionPlan
      .dieselComposition .dieselComposition dieselComposition_every_paragraph (.ca60023 (dieselDefinitionCase true))
  | .ca7337 => interpretationOf library fuelConveyanceCode fuelConveyancePlan
      .fuelConveyance .fuelConveyance fuelConveyance_every_paragraph (.ca7337 saleInTerminalCase)
  | .ca60048 => interpretationOf library fuelConveyanceCode fuelConveyancePlan
      .fuelConveyance .fuelConveyance fuelConveyance_every_paragraph (.ca60048 saleInTerminalCase)
  | .ca7320 => interpretationOf library highwayFuelParticipantsCode highwayFuelParticipantsPlan
      .highwayFuelParticipants .highwayFuelParticipants highwayFuelParticipants_every_paragraph (.ca7320 (deliveryExample false))
  | .ca60034 => interpretationOf library highwayFuelParticipantsCode highwayFuelParticipantsPlan
      .highwayFuelParticipants .highwayFuelParticipants highwayFuelParticipants_every_paragraph (.ca60034 (deliveryExample true))
  | .ca60058 => interpretationOf library highwayBackupTaxCode highwayBackupTaxPlan
      .highwayBackupTax .highwayBackupTax highwayBackupTax_every_paragraph (.ca60058 (deliveryExample true))
  | .ca7364 => interpretationOf library highwayBackupTaxCode highwayBackupTaxPlan
      .highwayBackupTax .highwayBackupTax highwayBackupTax_every_paragraph (.ca7364 (deliveryExample false))
  | .ca60100 => interpretationOf library fuelTransactionsExemptCode fuelTransactionsExemptPlan
      .fuelTransactionsExempt .fuelTransactionsExempt fuelTransactionsExempt_every_paragraph (.ca60100 (exciseExemptionExample true))
  | .ca7401 => interpretationOf library fuelTransactionsExemptCode fuelTransactionsExemptPlan
      .fuelTransactionsExempt .fuelTransactionsExempt fuelTransactionsExempt_every_paragraph (.ca7401 (exciseExemptionExample false))
  | .ca7402 => interpretationOf library motorPurchaseCardsCode motorPurchaseCardsPlan
      .motorPurchaseCards .motorPurchaseCards motorPurchaseCards_every_paragraph (.ca7402 (purchaseCardExample true))
  | .ca7403 => interpretationOf library motorPurchaseCardsCode motorPurchaseCardsPlan
      .motorPurchaseCards .motorPurchaseCards motorPurchaseCards_every_paragraph (.ca7403 (purchaseCardExample false))
  | .ca60039 => interpretationOf library transitOperationsCode transitOperationsPlan
      .transitOperations .transitOperations transitOperations_every_paragraph (.ca60039 (transitExample false))
  | .ca8101x6 => interpretationOf library transitOperationsCode transitOperationsPlan
      .transitOperations .transitOperations transitOperations_every_paragraph (.ca8101x6 (transitExample true))
  | .ca8655 => interpretationOf library transitOperationsCode transitOperationsPlan
      .transitOperations .transitOperations transitOperations_every_paragraph (.ca8655 (transitExample false))
  | .ca8655x5 => interpretationOf library schoolFuelTransferCode schoolFuelTransferPlan
      .schoolFuelTransfer .schoolFuelTransfer schoolFuelTransfer_every_paragraph (.ca8655x5 ⟨1984,60000000⟩)
  | .ca60101 => interpretationOf library dyedHighwayUsageCode dyedHighwayUsagePlan
      .dyedHighwayUsage .dyedHighwayUsage dyedHighwayUsage_every_paragraph (.ca60101 dyeHighwayExample)
  | .ca60102 => interpretationOf library dyeWarningsCode dyeWarningsPlan
      .dyeWarnings .dyeWarnings dyeWarnings_every_paragraph (.ca60102 noticeViolationExample)
  | .ca60105 => interpretationOf library dyePenaltiesCode dyePenaltiesPlan
      .dyePenalties .dyePenalties dyePenalties_every_paragraph (.ca60105 FuelSale.unposted)
  | .ca60106x3 => interpretationOf library falseFuelExemptionCode falseFuelExemptionPlan
      .falseFuelExemption .falseFuelExemption falseFuelExemption_every_paragraph (.ca60106x3 (falseFuelExample "60106.3"))
  | .ca7405 => interpretationOf library falseFuelExemptionCode falseFuelExemptionPlan
      .falseFuelExemption .falseFuelExemption falseFuelExemption_every_paragraph (.ca7405 (falseFuelExample "7405"))
  | .ca60503x2 => interpretationOf library falseFuelExemptionCode falseFuelExemptionPlan
      .falseFuelExemption .falseFuelExemption falseFuelExemption_every_paragraph (.ca60503x2 (falseFuelExample "60503.2"))
  | .ca7726 => interpretationOf library unlicensedFuelTaxCode unlicensedFuelTaxPlan
      .unlicensedFuelTax .unlicensedFuelTax unlicensedFuelTax_every_paragraph (.ca7726 missingFuelLicense)
  | .ca60361 => interpretationOf library unlicensedFuelTaxCode unlicensedFuelTaxPlan
      .unlicensedFuelTax .unlicensedFuelTax unlicensedFuelTax_every_paragraph (.ca60361 missingFuelLicense)
  | .ca7727 => interpretationOf library fuelPenaltyContestCode fuelPenaltyContestPlan
      .fuelPenaltyContest .fuelPenaltyContest fuelPenaltyContest_every_paragraph (.ca7727 (backupDueCase false))
  | .ca60361x5 => interpretationOf library fuelPenaltyContestCode fuelPenaltyContestPlan
      .fuelPenaltyContest .fuelPenaltyContest fuelPenaltyContest_every_paragraph (.ca60361x5 (backupDueCase true))
  | .ca8401 => interpretationOf library divertedFuelOffenseCode divertedFuelOffensePlan
      .divertedFuelOffense .divertedFuelOffense divertedFuelOffense_every_paragraph (.ca8401 shipmentCase)
  | .ca60701 => interpretationOf library divertedFuelOffenseCode divertedFuelOffensePlan
      .divertedFuelOffense .divertedFuelOffense divertedFuelOffense_every_paragraph (.ca60701 shipmentCase)
  | .ca60702 => interpretationOf library divertedFuelOffenseCode divertedFuelOffensePlan
      .divertedFuelOffense .divertedFuelOffense divertedFuelOffense_every_paragraph (.ca60702 shipmentCase)
  | .ca8404 => interpretationOf library falseFilingOffensesCode falseFilingOffensesPlan
      .falseFilingOffenses .falseFilingOffenses falseFilingOffenses_every_paragraph (.ca8404 falseDeclarationCase)
  | .ca60705 => interpretationOf library falseFilingOffensesCode falseFilingOffensesPlan
      .falseFilingOffenses .falseFilingOffenses falseFilingOffenses_every_paragraph (.ca60705 falseDeclarationCase)
  | .ca7152 => interpretationOf library falseFilingOffensesCode falseFilingOffensesPlan
      .falseFilingOffenses .falseFilingOffenses falseFilingOffenses_every_paragraph (.ca7152 falseDeclarationCase)
  | .ca8402 => interpretationOf library ordinaryMotorViolationCode ordinaryMotorViolationPlan
      .ordinaryMotorViolation .ordinaryMotorViolation ordinaryMotorViolation_every_paragraph (.ca8402 ⟨true,false,false,false,false,true⟩)
  | .ca7360 => interpretationOf library stateFuelRatesCode stateFuelRatesPlan
      .stateFuelRates .stateFuelRates stateFuelRates_every_paragraph (.ca7360 (mainFuelCase false))
  | .ca60050 => interpretationOf library stateFuelRatesCode stateFuelRatesPlan
      .stateFuelRates .stateFuelRates stateFuelRates_every_paragraph (.ca60050 (mainFuelCase true))
  | .ca60115 => interpretationOf library interstateDieselAccountsCode interstateDieselAccountsPlan
      .interstateDieselAccounts .interstateDieselAccounts interstateDieselAccounts_every_paragraph (.ca60115 (dieselAccountCase 600))
  | .ca60202 => interpretationOf library interstateDieselAccountsCode interstateDieselAccountsPlan
      .interstateDieselAccounts .interstateDieselAccounts interstateDieselAccounts_every_paragraph (.ca60202 (dieselAccountCase 600))
  | .ca60116 => interpretationOf library dieselPriceSeriesCode dieselPriceSeriesPlan
      .dieselPriceSeries .dieselPriceSeries dieselPriceSeries_every_paragraph (.ca60116 fuelSurveyCase)
  | .ca60122 => interpretationOf library fuelFourDayEntryCode fuelFourDayEntryPlan
      .fuelFourDayEntry .fuelFourDayEntry fuelFourDayEntry_every_paragraph (.ca60122 tripEntryCase)
  | .ca8708 => interpretationOf library fuelFourDayEntryCode fuelFourDayEntryPlan
      .fuelFourDayEntry .fuelFourDayEntry fuelFourDayEntry_every_paragraph (.ca8708 tripEntryCase)
  | .ca9401 => interpretationOf library reciprocalFuelAgreementsCode reciprocalFuelAgreementsPlan
      .reciprocalFuelAgreements .reciprocalFuelAgreements reciprocalFuelAgreements_every_paragraph (.ca9401 ⟨true,.otherState,true,true,true,true,true,true⟩)
  | .ca9407 => interpretationOf library iftaFuelPowersCode iftaFuelPowersPlan
      .iftaFuelPowers .iftaFuelPowers iftaFuelPowers_every_paragraph (.ca9407 ⟨.sanctions,true,true⟩)
  | .ca9420 => interpretationOf library iftaFuelDecalsCode iftaFuelDecalsPlan
      .iftaFuelDecals .iftaFuelDecals iftaFuelDecals_every_paragraph (.ca9420 fuelDecalsCase)
  | .ca9430 => interpretationOf library iftaInformationCode iftaInformationPlan
      .iftaInformation .iftaInformation iftaInformation_every_paragraph (.ca9430 ⟨true,.member,false,true⟩)
  | .ca8651x7 => interpretationOf library alternativeFuelAnnualCode alternativeFuelAnnualPlan
      .alternativeFuelAnnual .alternativeFuelAnnual alternativeFuelAnnual_every_paragraph (.ca8651x7 flatExample)
  | .ca8604 => interpretationOf library coveredUseFuelsCode coveredUseFuelsPlan
      .coveredUseFuels .coveredUseFuels coveredUseFuels_every_paragraph (.ca8604 alternativeIdentity)
  | .ca8657 => interpretationOf library coveredUseFuelsCode coveredUseFuelsPlan
      .coveredUseFuels .coveredUseFuels coveredUseFuels_every_paragraph (.ca8657 {alternativeIdentity with alcohol := true, producedForPropulsionByFederalStandards := true})
  | .ca8605 => interpretationOf library alternativeRoadsCode alternativeRoadsPlan
      .alternativeRoads .alternativeRoads alternativeRoads_every_paragraph (.ca8605 ⟨true,true,true,true,false⟩)
  | .ca8652 => interpretationOf library farmConstructionUseCode farmConstructionUsePlan
      .farmConstructionUse .farmConstructionUse farmConstructionUse_every_paragraph (.ca8652 ⟨.husbandry true true true true,true⟩)
  | .ca8654 => interpretationOf library federalRoadFuelCode federalRoadFuelPlan
      .federalRoadFuel .federalRoadFuel federalRoadFuel_every_paragraph (.ca8654 [militaryRoadExample,⟨2500,true,false,false,false,false,true⟩])
  | .ca7389 => interpretationOf library aircraftJetUsersCode aircraftJetUsersPlan
      .aircraftJetUsers .aircraftJetUsers aircraftJetUsers_every_paragraph (.ca7389 jetExample)
  | .ca8651 => interpretationOf library generalUseFuelCode generalUseFuelPlan
      .generalUseFuel .generalUseFuel generalUseFuel_every_paragraph (.ca8651 ordinaryRoadCase)
  | .ca8651x4 => interpretationOf library specificUseFuelCode specificUseFuelPlan
      .specificUseFuel .specificUseFuel specificUseFuel_every_paragraph (.ca8651x4 (specificFuelRateExample "8651.4"))
  | .ca8651x5 => interpretationOf library specificUseFuelCode specificUseFuelPlan
      .specificUseFuel .specificUseFuel specificUseFuel_every_paragraph (.ca8651x5 (specificFuelRateExample "8651.5"))
  | .ca8651x6 => interpretationOf library specificUseFuelCode specificUseFuelPlan
      .specificUseFuel .specificUseFuel specificUseFuel_every_paragraph (.ca8651x6 (specificFuelRateExample "8651.6"))
  | .ca8651x8 => interpretationOf library specificUseFuelCode specificUseFuelPlan
      .specificUseFuel .specificUseFuel specificUseFuel_every_paragraph (.ca8651x8 (specificFuelRateExample "8651.8"))
  | .ca8651x9 => interpretationOf library specificUseFuelCode specificUseFuelPlan
      .specificUseFuel .specificUseFuel specificUseFuel_every_paragraph (.ca8651x9 (specificFuelRateExample "8651.9"))
  | .ca8608 => interpretationOf library useFuelQuarterlyCode useFuelQuarterlyPlan
      .useFuelQuarterly .useFuelQuarterly useFuelQuarterly_every_paragraph (.ca8608 useReturnCase)
  | .ca8752 => interpretationOf library useFuelQuarterlyCode useFuelQuarterlyPlan
      .useFuelQuarterly .useFuelQuarterly useFuelQuarterly_every_paragraph (.ca8752 useReturnCase)
  | .ca8610 => interpretationOf library vendorUseCollectionsCode vendorUseCollectionsPlan
      .vendorUseCollections .vendorUseCollections vendorUseCollections_every_paragraph (.ca8610 vendorCase)
  | .ca8732 => interpretationOf library vendorUseCollectionsCode vendorUseCollectionsPlan
      .vendorUseCollections .vendorUseCollections vendorUseCollections_every_paragraph (.ca8732 vendorCase)
  | .ca8732x1 => interpretationOf library publicFuelTransferCode publicFuelTransferPlan
      .publicFuelTransfer .publicFuelTransfer publicFuelTransfer_every_paragraph (.ca8732x1 ⟨true,true,true,true,true,true⟩)
  | .ca8716 => interpretationOf library formerFuelVendorCode formerFuelVendorPlan
      .formerFuelVendor .formerFuelVendor formerFuelVendor_every_paragraph (.ca8716 vendorTransferCase)
  | .ca9302 => interpretationOf library useRefundFundCode useRefundFundPlan
      .useRefundFund .useRefundFund useRefundFund_every_paragraph (.ca9302 ⟨1000000,120000⟩)
  | .ca19902 => interpretationOf library pteEntityDefinitionCode pteEntityDefinitionPlan
      .pteEntityDefinition .pteEntityDefinition pteEntityDefinition_every_paragraph (.ca19902 (pteEntityCase false))
  | .ca19912 => interpretationOf library pteEntityDefinitionCode pteEntityDefinitionPlan
      .pteEntityDefinition .pteEntityDefinition pteEntityDefinition_every_paragraph (.ca19912 (pteEntityCase true))
  | .ca19900 => interpretationOf library pteElectiveIncomeCode pteElectiveIncomePlan
      .pteElectiveIncome .pteElectiveIncome pteElectiveIncome_every_paragraph (.ca19900 (pteEntityCase false))
  | .ca19910 => interpretationOf library pteElectiveIncomeCode pteElectiveIncomePlan
      .pteElectiveIncome .pteElectiveIncome pteElectiveIncome_every_paragraph (.ca19910 (pteEntityCase true))
  | .ca19904 => interpretationOf library pteEntityInstallmentsCode pteEntityInstallmentsPlan
      .pteEntityInstallments .pteEntityInstallments pteEntityInstallments_every_paragraph (.ca19904 (entityPaymentCase false))
  | .ca19914 => interpretationOf library pteEntityInstallmentsCode pteEntityInstallmentsPlan
      .pteEntityInstallments .pteEntityInstallments pteEntityInstallments_every_paragraph (.ca19914 (entityPaymentCase true))
  | .ca19906 => interpretationOf library pteStatutoryWindowsCode pteStatutoryWindowsPlan
      .pteStatutoryWindows .pteStatutoryWindows pteStatutoryWindows_every_paragraph (.ca19906 ⟨2025,true,none⟩)
  | .ca19916 => interpretationOf library pteStatutoryWindowsCode pteStatutoryWindowsPlan
      .pteStatutoryWindows .pteStatutoryWindows pteStatutoryWindows_every_paragraph (.ca19916 ⟨2026,true,none⟩)
  | .ca10878 => interpretationOf library dmvReferredChargesCode dmvReferredChargesPlan
      .dmvReferredCharges .dmvReferredCharges dmvReferredCharges_every_paragraph (.ca10878 vehicleReferralCase)
  | .ca19280 => interpretationOf library criminalCourtReferralsCode criminalCourtReferralsPlan
      .criminalCourtReferrals .criminalCourtReferrals criminalCourtReferrals_every_paragraph (.ca19280 courtChargeCase)

def catalog : List Code := [
  .ca7056, .ca42110, .ca7056x5, .ca42106, .ca60204,
  .ca7652x5, .ca60204x5, .ca7652x7, .ca60204x6, .ca7652x8,
  .ca60107, .ca7403x2, .ca8302, .ca60605, .ca60043,
  .ca60205x5, .ca60603, .ca60201x3, .ca7658x5, .ca30181,
  .ca7338, .ca60033, .ca60181, .ca7506, .ca60151,
  .ca60161, .ca60171, .ca7491, .ca7361, .ca60050x1,
  .ca7653, .ca60201x1, .ca7361x1, .ca7361x2, .ca60050x2,
  .ca60052, .ca7363, .ca7370, .ca7371, .ca60059,
  .ca60060, .ca7372, .ca60063, .ca7373, .ca60064,
  .ca60022, .ca60023, .ca7337, .ca60048, .ca7320,
  .ca60034, .ca60058, .ca7364, .ca60100, .ca7401,
  .ca7402, .ca7403, .ca60039, .ca8101x6, .ca8655,
  .ca8655x5, .ca60101, .ca60102, .ca60105, .ca60106x3,
  .ca7405, .ca60503x2, .ca7726, .ca60361, .ca7727,
  .ca60361x5, .ca8401, .ca60701, .ca60702, .ca8404,
  .ca60705, .ca7152, .ca8402, .ca7360, .ca60050,
  .ca60115, .ca60202, .ca60116, .ca60122, .ca8708,
  .ca9401, .ca9407, .ca9420, .ca9430, .ca8651x7,
  .ca8604, .ca8657, .ca8605, .ca8652, .ca8654,
  .ca7389, .ca8651, .ca8651x4, .ca8651x5, .ca8651x6,
  .ca8651x8, .ca8651x9, .ca8608, .ca8752, .ca8610,
  .ca8732, .ca8732x1, .ca8716, .ca9302, .ca19902,
  .ca19912, .ca19900, .ca19910, .ca19904, .ca19914,
  .ca19906, .ca19916, .ca10878, .ca19280]
end TaxLaw.StateProcedureRegionalRecordAccessLaw
