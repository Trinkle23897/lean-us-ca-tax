import TaxLaw.AdviserDisclosureSanctions
import TaxLaw.AtACaliforniaDealership
import TaxLaw.BatteryAtSolarHome
import TaxLaw.CompensationAndTwoReturns
import TaxLaw.DeliveringFTBNotices
import TaxLaw.EarlierDistributionsAndTax
import TaxLaw.EntityReturnConditions
import TaxLaw.FundraisingWithBenefits
import TaxLaw.InaccurateIncomeReturn
import TaxLaw.LLCMemberConsent
import TaxLaw.OmittedTransactionInformation
import TaxLaw.OneTransferAtTwoLevels
import TaxLaw.OwnerCountPenalties
import TaxLaw.PenaltiesOnDisputedItems
import TaxLaw.QualifiedRefuelingStation
import TaxLaw.ReliefForNewLaws
import TaxLaw.SelectingWithholding
import TaxLaw.ShareAndPatronageReturns
import TaxLaw.StateInformationReports
import TaxLaw.TrustNoticesAndCharity
import TaxLaw.UntimelyAdviserLists
import TaxLaw.WithholdingRelief
import TaxLaw.HouseholdCreditsTexts
namespace TaxLaw.HouseholdCreditsLaw
open Lean
open CodeConstructionLaw (Judgments)
set_option maxHeartbeats 8000000

inductive Question where
  | adviserSanction (facts : AdviserPenalty)
  | listDisclosure (facts : ListDuty)
  | disclosureDuty (facts : DisclosureDuty)
  | cleanVehicleTerms (facts : VehicleQuestion)
  | procedureScope (facts : ProcedureQuestions)
  | cleanSystem (facts : Residential)
  | imputedRecovery (facts : Recovery)
  | companyEV (facts : Commercial)
  | deficiencyRebate (facts : DeficiencyQuery)
  | ftbCommunication (facts : FTBNotice)
  | efficiencyItem (facts : Insulation)
  | corporateK1 (facts : CorporateReports)
  | changesOnStateAudit (facts : AuditInTwoPlaces)
  | partnershipLitigation (facts : AuditLimitCases)
  | penaltyCollection (facts : FraudOrProcedure)
  | charityDisclosure (facts : EventDisclosure)
  | reviewYearAggregate (facts : ImputedPayment)
  | incomeAccuracy (facts : Inaccuracy)
  | memberConsent (facts : LLCReporting)
  | whoPaysAdjustment (facts : AdjustmentRequest)
  | scheduleCredit (facts : Older)
  | omittedTransaction (facts : DisclosurePenalty)
  | ownerCountFine (facts : LateEntity)
  | ownerStatementsDuty (facts : PartnershipReturn)
  | auditElection (facts : PartnershipAction)
  | disputedAmount (facts : DisputedItems)
  | causeAndGoodFaith (facts : PenaltyDefense)
  | portCredit (facts : RefuelQuestion)
  | newStateLaw (facts : FirstYearCases)
  | thirdPartyPayment (facts : ThirdPartyPayment)
  | annualSaver (facts : RetirementQuestions)
  | incidentsAudit (facts : Incidentals)
  | paymentSource (facts : PaymentInstruction)
  | boatsAndCooperatives (facts : OtherStatement)
  | payBoost (facts : PaySection)
  | stateReports (facts : SpecialReport)
  | beneficiariesAndTrust (facts : TrustInformation)
  | lateAdviseeList (facts : ListPenalty)
  | levyNotice (facts : WithholdOrder)
  | payTax (facts : ExtraPay.Claim)
  | disabilityBill (facts : Subclauses.DisabilityHome)
  | saverTax (facts : TwoRoths)
  | solarTax (facts : OwnerSolar)
  | autoTax (facts : CaliforniaAutoSale)
  | auditTax (facts : PartnershipTransfer)
  deriving Repr, ToJson, FromJson

inductive Reply where
  | adviserSanction (v : Judgments DisclosureSanction)
  | listDisclosure (v : Judgments DisclosureFinding)
  | disclosureDuty (v : Judgments DisclosureFinding)
  | cleanVehicleTerms (v : Judgments VehicleLawEffect)
  | procedureScope (v : Judgments ProcessEffect)
  | cleanSystem (v : Judgments CleanCreditAnswer)
  | imputedRecovery (v : Judgments RecoveryFinding)
  | companyEV (v : Judgments VehicleLawEffect)
  | deficiencyRebate (v : Judgments ComputationEffect)
  | ftbCommunication (v : Judgments ProcessEffect)
  | efficiencyItem (v : Judgments CleanCreditAnswer)
  | corporateK1 (v : Judgments FilingFinding)
  | changesOnStateAudit (v : Judgments AuditOutcome)
  | partnershipLitigation (v : Judgments AuditOutcome)
  | penaltyCollection (v : Judgments ComputationEffect)
  | charityDisclosure (v : Judgments EventResult)
  | reviewYearAggregate (v : Judgments AuditOutcome)
  | incomeAccuracy (v : Judgments ComputationEffect)
  | memberConsent (v : Judgments LLCResult)
  | whoPaysAdjustment (v : Judgments AuditOutcome)
  | scheduleCredit (v : Judgments ScheduleAnswer)
  | omittedTransaction (v : Judgments DisclosureSanction)
  | ownerCountFine (v : Judgments FilingSanction)
  | ownerStatementsDuty (v : Judgments BbaEffect)
  | auditElection (v : Judgments BbaEffect)
  | disputedAmount (v : Judgments ComputationEffect)
  | causeAndGoodFaith (v : Judgments ComputationEffect)
  | portCredit (v : Judgments VehicleLawEffect)
  | newStateLaw (v : Judgments ProcessEffect)
  | thirdPartyPayment (v : Judgments AuditOutcome)
  | annualSaver (v : Judgments SavingsResult)
  | incidentsAudit (v : Judgments AuditOutcome)
  | paymentSource (v : Judgments AuditOutcome)
  | boatsAndCooperatives (v : Judgments AuditOutcome)
  | payBoost (v : Judgments WageEffect)
  | stateReports (v : Judgments AuditOutcome)
  | beneficiariesAndTrust (v : Judgments ComputationEffect)
  | lateAdviseeList (v : Judgments DisclosureSanction)
  | levyNotice (v : Judgments AuditOutcome)
  | payTax (v : PayTax)
  | disabilityBill (v : AfterCredit)
  | saverTax (v : AfterCredit)
  | solarTax (v : EnergyAndAssessment)
  | autoTax (v : CarAndIncomeTax)
  | auditTax (v : AssessmentAtBothLevels)
  deriving Repr, ToJson, DecidableEq
end TaxLaw.HouseholdCreditsLaw
