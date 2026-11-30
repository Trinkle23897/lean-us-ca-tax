import TaxLaw.ReturnsAndCollectionTexts
import TaxLaw.SellerQuarterlyFiling
import TaxLaw.UsingEitherReturn
import TaxLaw.AviationInformationReturn
import TaxLaw.TimeAndCauseForSalesTax
import TaxLaw.SpousesAndDealerLiability
import TaxLaw.ElectronicSellerPayments
import TaxLaw.FuelPrepaymentAccounts
import TaxLaw.SellerSecurity
import TaxLaw.SalesDeterminations
import TaxLaw.ClocksOnSalesNotices
import TaxLaw.EmergencyRedetermination
import TaxLaw.SalesTaxLiensAndWarrants
import TaxLaw.DispositionOfSeizedAssets
import TaxLaw.BusinessTransfersAndControl
import TaxLaw.InstallmentAfterFinality
import TaxLaw.PublicCollectionAgreements
import TaxLaw.OffsetOnBothReturns
import TaxLaw.EntitlementToFederalRefunds
import TaxLaw.LargeAndTentativeRefunds
import TaxLaw.WrittenIncomeTaxAdvice
import TaxLaw.CaliforniaClaimsAndAgreements
import TaxLaw.InterestOnReturnedSalesTax
import TaxLaw.PreservingSalesClaims
import TaxLaw.RecoveringAnErroneousSalesRefund
import TaxLaw.PayingInPlaceOfRetailers
import TaxLaw.PermittedUsesOfSalesRecords
import TaxLaw.HistoricalAmnesty
import TaxLaw.AuditingWithTheSeller
import TaxLaw.HoldingSalesTaxHearings
import TaxLaw.ReleasingStateLevies
import TaxLaw.LienDischargeAndPriority
import TaxLaw.CollectionAndAdvisorClaims
import TaxLaw.FeesForHearingAndTrial
import TaxLaw.SettlingDisputesAndDebts
import TaxLaw.AllocatingRetailReceipts
import TaxLaw.TransportationAppropriations
namespace TaxLaw.ReturnsAndCollectionLaw
open Lean
set_option maxHeartbeats 6700000
inductive Question where
 | filing (facts : FilingEvent)
 | useRoute (facts : Consumption)
 | line91 (facts : PaidUse)
 | aviation (facts : Merchants.AircraftReport)
 | timing (facts : DelayFacts)
 | advance (facts : PrepayTest)
 | late (facts : PaymentError)
 | spouseClaim (facts : SpouseClaim)
 | electronic (facts : Wire)
 | fuelAccount (facts : FuelFacts)
 | collateral (facts : Collateral)
 | assessment (facts : AssessmentFacts)
 | account (facts : AssessmentAmount)
 | limitation (facts : TimingFacts)
 | notice (facts : Delivery)
 | ordinaryAppeal (facts : Ordinary)
 | change (facts : Increase)
 | jeopardy (facts : Expedited)
 | holding (facts : WithholdFacts)
 | lawsuit (facts : StateAction)
 | enforcement (facts : Enforcement)
 | assetSale (facts : Auction)
 | owners (facts : BusinessChange)
 | agreement (facts : AgreementEvent)
 | authorization (facts : CollectionScope)
 | tolling (facts : TollTest)
 | incomeClock (facts : IncomeDates)
 | disabilityClaim (facts : WithDisability)
 | certification (facts : ReleaseRefund.Certified)
 | ftbRepayment (facts : Reimbursement)
 | federalAndStateRefund (facts : ReliefAndDebt)
 | federalEntitlement (facts : Entitlement)
 | committeeRefund (facts : LargeClaim)
 | carryRefund (facts : Adjustment)
 | writtenRelief (facts : Opinion)
 | stateClaimLate (facts : FtbClaim)
 | sellerClocks (facts : SalesTiming)
 | salesRefundDirection (facts : SellerRepayment)
 | returnedSalesInterest (facts : SalesInterest)
 | sellerPreservation (facts : SalesProcess)
 | agencyRecovery (facts : SalesRecovery)
 | sellerDirect (facts : SelfPay)
 | agencyRules (facts : SalesAgency)
 | confidentiality (facts : SalesPrivacy)
 | oldAmnesty (facts : Amnesty)
 | auditRelief (facts : JointAudit)
 | hearingRights (facts : RightsProceeding)
 | restoreLevy (facts : LevyQuestion)
 | releaseProperty (facts : ReleaseQuestion)
 | courtRecovery (facts : TaxSuit)
 | proceedingExpenses (facts : ProceedingCost)
 | resolutionByAgreement (facts : ResolveDebt)
 | receiptsAllocation (facts : AccountReceipt)
 | transportation (facts : Infrastructure)
 | violations (facts : SalesViolation)
 deriving Repr,ToJson,FromJson
inductive Reply where
 | filing (v : FilingDuty)
 | useRoute (v : Destination)
 | line91 (v : Posting)
 | aviation (v : DataDuty)
 | timing (v : Power)
 | advance (v : AdvanceDuty)
 | late (v : LateCharge)
 | spouseClaim (v : SpousalRemedy)
 | electronic (v : Responsibility)
 | fuelAccount (v : FuelEntry)
 | collateral (v : BondDuty)
 | assessment (v : AssessmentEffect)
 | account (v : DeterminationBalance)
 | limitation (v : ClockResult)
 | notice (v : NoticeDay)
 | ordinaryAppeal (v : PetitionResult)
 | change (v : Variation)
 | jeopardy (v : JeopardyOrder)
 | holding (v : Restriction)
 | lawsuit (v : JudicialPower)
 | enforcement (v : InterestInProperty)
 | assetSale (v : AssetDuty)
 | owners (v : OwnerExposure)
 | agreement (v : PlanEffect)
 | authorization (v : Authority)
 | tolling (v : Nat)
 | incomeClock (v : IncomeTiming)
 | disabilityClaim (v : CollectibleAfterPause)
 | certification (v : Bool)
 | ftbRepayment (v : RefundAction)
 | federalAndStateRefund (v : AppliedRefund)
 | federalEntitlement (v : RefundRule)
 | committeeRefund (v : CommitteeOrder)
 | carryRefund (v : AdjustmentOrder)
 | writtenRelief (v : TraderRights.Reductions)
 | stateClaimLate (v : FtbRight)
 | sellerClocks (v : SalesWindows)
 | salesRefundDirection (v : RecipientOrder)
 | returnedSalesInterest (v : InterestOnReturn)
 | sellerPreservation (v : SalesInstruction)
 | agencyRecovery (v : SalesResponse)
 | sellerDirect (v : SelfPayEffect)
 | agencyRules (v : AdministrativeRule)
 | confidentiality (v : SalesPrivacyEffect)
 | oldAmnesty (v : AmnestyResult)
 | auditRelief (v : JointAuditEffect)
 | hearingRights (v : RightsInstruction)
 | restoreLevy (v : LevyOrder)
 | releaseProperty (v : DischargeRule)
 | courtRecovery (v : SuitEffect)
 | proceedingExpenses (v : CostAward)
 | resolutionByAgreement (v : Negotiated)
 | receiptsAllocation (v : RetailAllocation)
 | transportation (v : FundInstructions)
 | violations (v : Sanction)
 deriving Repr,ToJson,DecidableEq
end TaxLaw.ReturnsAndCollectionLaw
