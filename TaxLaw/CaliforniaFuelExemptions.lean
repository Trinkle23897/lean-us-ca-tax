import TaxLaw.ImmediateFuelAssessments
import TaxLaw.FuelAndSalesOffenses
namespace TaxLaw.StateProcedureLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

inductive FuelTransactionsExemptQuestion where
  | ca60100 (facts : ExciseFuelEvent)
  | ca7401 (facts : ExciseFuelEvent)
  deriving Repr, ToJson, FromJson

def fuelTransactionsExemptPlan : FuelTransactionsExemptQuestion → Plan FuelEffect
  | .ca60100 x => fuelExemptionRows "60100" x
  | .ca7401 x => fuelExemptionRows "7401" x

abbrev fuelTransactionsExemptRule := readPlan fuelTransactionsExemptPlan
theorem fuelTransactionsExempt_cases (key : String) (x : FuelTransactionsExemptQuestion) (v : Judgments FuelEffect) :
    resolve (fuelTransactionsExemptRule key) x = some v ↔ permits (fuelTransactionsExemptRule key) x v :=
  prescribed_effect _ _ _

inductive MotorPurchaseCardsQuestion where
  | ca7402 (facts : MotorFuelCard)
  | ca7403 (facts : MotorFuelCard)
  deriving Repr, ToJson, FromJson

def motorPurchaseCardsPlan : MotorPurchaseCardsQuestion → Plan Effect
  | .ca7402 x => purchaseCardRows "7402" x
  | .ca7403 x => purchaseCardRows "7403" x

abbrev motorPurchaseCardsRule := readPlan motorPurchaseCardsPlan
theorem motorPurchaseCards_cases (key : String) (x : MotorPurchaseCardsQuestion) (v : Judgments Effect) :
    resolve (motorPurchaseCardsRule key) x = some v ↔ permits (motorPurchaseCardsRule key) x v :=
  prescribed_effect _ _ _

inductive TransitOperationsQuestion where
  | ca60039 (facts : TransitUse)
  | ca8101x6 (facts : TransitUse)
  | ca8655 (facts : TransitUse)
  deriving Repr, ToJson, FromJson

def transitOperationsPlan : TransitOperationsQuestion → Plan FuelEffect
  | .ca60039 x => transitOperationRows "60039" x
  | .ca8101x6 x => transitOperationRows "8101.6" x
  | .ca8655 x => transitOperationRows "8655" x

abbrev transitOperationsRule := readPlan transitOperationsPlan
theorem transitOperations_cases (key : String) (x : TransitOperationsQuestion) (v : Judgments FuelEffect) :
    resolve (transitOperationsRule key) x = some v ↔ permits (transitOperationsRule key) x v :=
  prescribed_effect _ _ _

inductive SchoolFuelTransferQuestion where
  | ca8655x5 (facts : TransitLoss)
  deriving Repr, ToJson, FromJson

def schoolFuelTransferPlan : SchoolFuelTransferQuestion → Plan Effect
  | .ca8655x5 x => schoolTransitTransferRows "8655.5" x

abbrev schoolFuelTransferRule := readPlan schoolFuelTransferPlan
theorem schoolFuelTransfer_cases (key : String) (x : SchoolFuelTransferQuestion) (v : Judgments Effect) :
    resolve (schoolFuelTransferRule key) x = some v ↔ permits (schoolFuelTransferRule key) x v :=
  prescribed_effect _ _ _

inductive DyedHighwayUsageQuestion where
  | ca60101 (facts : DyedHighwayUse)
  deriving Repr, ToJson, FromJson

def dyedHighwayUsagePlan : DyedHighwayUsageQuestion → Plan Effect
  | .ca60101 x => dyedUseRows "60101" x

abbrev dyedHighwayUsageRule := readPlan dyedHighwayUsagePlan
theorem dyedHighwayUsage_cases (key : String) (x : DyedHighwayUsageQuestion) (v : Judgments Effect) :
    resolve (dyedHighwayUsageRule key) x = some v ↔ permits (dyedHighwayUsageRule key) x v :=
  prescribed_effect _ _ _

inductive DyeWarningsQuestion where
  | ca60102 (facts : FuelSale.NoticeFacts)
  deriving Repr, ToJson, FromJson

def dyeWarningsPlan : DyeWarningsQuestion → Plan Effect
  | .ca60102 x => dyeNoticeRows "60102" x

abbrev dyeWarningsRule := readPlan dyeWarningsPlan
theorem dyeWarnings_cases (key : String) (x : DyeWarningsQuestion) (v : Judgments Effect) :
    resolve (dyeWarningsRule key) x = some v ↔ permits (dyeWarningsRule key) x v :=
  prescribed_effect _ _ _

inductive DyePenaltiesQuestion where
  | ca60105 (facts : FuelSale.Marked)
  deriving Repr, ToJson, FromJson

def dyePenaltiesPlan : DyePenaltiesQuestion → Plan Effect
  | .ca60105 x => dyeViolationRows "60105" x

abbrev dyePenaltiesRule := readPlan dyePenaltiesPlan
theorem dyePenalties_cases (key : String) (x : DyePenaltiesQuestion) (v : Judgments Effect) :
    resolve (dyePenaltiesRule key) x = some v ↔ permits (dyePenaltiesRule key) x v :=
  prescribed_effect _ _ _

inductive FalseFuelExemptionQuestion where
  | ca60106x3 (facts : FuelCertificate)
  | ca7405 (facts : FuelCertificate)
  | ca60503x2 (facts : FuelCertificate)
  deriving Repr, ToJson, FromJson

def falseFuelExemptionPlan : FalseFuelExemptionQuestion → Plan FuelEffect
  | .ca60106x3 x => falseFuelRows "60106.3" x
  | .ca7405 x => falseFuelRows "7405" x
  | .ca60503x2 x => falseFuelRows "60503.2" x

abbrev falseFuelExemptionRule := readPlan falseFuelExemptionPlan
theorem falseFuelExemption_cases (key : String) (x : FalseFuelExemptionQuestion) (v : Judgments FuelEffect) :
    resolve (falseFuelExemptionRule key) x = some v ↔ permits (falseFuelExemptionRule key) x v :=
  prescribed_effect _ _ _

inductive UnlicensedFuelTaxQuestion where
  | ca7726 (facts : FuelLicenseAssessment)
  | ca60361 (facts : FuelLicenseAssessment)
  deriving Repr, ToJson, FromJson

def unlicensedFuelTaxPlan : UnlicensedFuelTaxQuestion → Plan FuelEffect
  | .ca7726 x => unlicensedFuelRows "7726" x
  | .ca60361 x => unlicensedFuelRows "60361" x

abbrev unlicensedFuelTaxRule := readPlan unlicensedFuelTaxPlan
theorem unlicensedFuelTax_cases (key : String) (x : UnlicensedFuelTaxQuestion) (v : Judgments FuelEffect) :
    resolve (unlicensedFuelTaxRule key) x = some v ↔ permits (unlicensedFuelTaxRule key) x v :=
  prescribed_effect _ _ _

inductive FuelPenaltyContestQuestion where
  | ca7727 (facts : BackupDetermination)
  | ca60361x5 (facts : BackupDetermination)
  deriving Repr, ToJson, FromJson

def fuelPenaltyContestPlan : FuelPenaltyContestQuestion → Plan FuelEffect
  | .ca7727 x => backupAssessmentRows "7727" x
  | .ca60361x5 x => backupAssessmentRows "60361.5" x

abbrev fuelPenaltyContestRule := readPlan fuelPenaltyContestPlan
theorem fuelPenaltyContest_cases (key : String) (x : FuelPenaltyContestQuestion) (v : Judgments FuelEffect) :
    resolve (fuelPenaltyContestRule key) x = some v ↔ permits (fuelPenaltyContestRule key) x v :=
  prescribed_effect _ _ _

inductive DivertedFuelOffenseQuestion where
  | ca8401 (facts : FuelShipmentCase)
  | ca60701 (facts : FuelShipmentCase)
  | ca60702 (facts : FuelShipmentCase)
  deriving Repr, ToJson, FromJson

def divertedFuelOffensePlan : DivertedFuelOffenseQuestion → Plan ShippingEffect
  | .ca8401 x => fuelShipmentRows "8401" x
  | .ca60701 x => fuelShipmentRows "60701" x
  | .ca60702 x => fuelShipmentRows "60702" x

abbrev divertedFuelOffenseRule := readPlan divertedFuelOffensePlan
theorem divertedFuelOffense_cases (key : String) (x : DivertedFuelOffenseQuestion) (v : Judgments ShippingEffect) :
    resolve (divertedFuelOffenseRule key) x = some v ↔ permits (divertedFuelOffenseRule key) x v :=
  prescribed_effect _ _ _

inductive FalseFilingOffensesQuestion where
  | ca8404 (facts : FuelFilingOffense)
  | ca60705 (facts : FuelFilingOffense)
  | ca7152 (facts : FuelFilingOffense)
  deriving Repr, ToJson, FromJson

def falseFilingOffensesPlan : FalseFilingOffensesQuestion → Plan Effect
  | .ca8404 x => filingCrimeRows "8404" x
  | .ca60705 x => filingCrimeRows "60705" x
  | .ca7152 x => filingCrimeRows "7152" x

abbrev falseFilingOffensesRule := readPlan falseFilingOffensesPlan
theorem falseFilingOffenses_cases (key : String) (x : FalseFilingOffensesQuestion) (v : Judgments Effect) :
    resolve (falseFilingOffensesRule key) x = some v ↔ permits (falseFilingOffensesRule key) x v :=
  prescribed_effect _ _ _

inductive OrdinaryMotorViolationQuestion where
  | ca8402 (facts : OrdinaryFuelViolation)
  deriving Repr, ToJson, FromJson

def ordinaryMotorViolationPlan : OrdinaryMotorViolationQuestion → Plan Effect
  | .ca8402 x => ordinaryFuelViolationRows "8402" x

abbrev ordinaryMotorViolationRule := readPlan ordinaryMotorViolationPlan
theorem ordinaryMotorViolation_cases (key : String) (x : OrdinaryMotorViolationQuestion) (v : Judgments Effect) :
    resolve (ordinaryMotorViolationRule key) x = some v ↔ permits (ordinaryMotorViolationRule key) x v :=
  prescribed_effect _ _ _

end TaxLaw.StateProcedureLaw
