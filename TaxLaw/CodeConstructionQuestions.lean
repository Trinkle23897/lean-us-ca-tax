import TaxLaw.CodeConstructionTexts
import TaxLaw.CaliforniaDefinedTerms
import TaxLaw.FederalContinuation
import TaxLaw.DefaultRevenueProcedure
import TaxLaw.BoardAndLegislature
import TaxLaw.MandatedCreditStudies
import TaxLaw.ReadingEveryParagraph
import TaxLaw.JointFederalAndStateFilings
import TaxLaw.InnocentJointFiler
import TaxLaw.NonresidentGroups
import TaxLaw.MandatoryFederalReturns
import TaxLaw.ReturnFormElections
import TaxLaw.OrdinaryTaxDeadlines
import TaxLaw.MilitaryFilingPeriod
import TaxLaw.AdditionalStateRelief
import TaxLaw.EFilePreparerOrBusiness
import TaxLaw.SignatureAndFilingStatus
import TaxLaw.CopyPeriodAndRecords
namespace TaxLaw.CodeConstructionLaw
open Lean
open TaxLaw.ReturnsAndCollectionLaw (resolve permits Resolution casesFor resolve_by_cases prescribed_effect)
set_option maxHeartbeats 6700000
inductive Question where
 | continuity (facts : Preliminary)
 | wordSense (facts : WordUse)
 | titleTransition (facts : FederalContinuity)
 | localProcedure (facts : RevenueAction)
 | boardPlan (facts : PublicBody)
 | mandatedStudies (facts : Studies)
 | amendedState (facts : ChangedFiling)
 | filingProfile (facts : JointReading)
 | partnerReport (facts : PartnerWages)
 | spousalReview (facts : FilerRelief)
 | groupReview (facts : GroupInquiry)
 | dutyReview (facts : MandatoryReturn)
 | taxpayerDuty (facts : StateFiler)
 | wageObligation (facts : WageJoint)
 | formContents (facts : ReturnForm)
 | lastDay (facts : FilingDates)
 | serviceClock (facts : ServiceTime)
 | disasterTime (facts : EmergencyPlan)
 | filingMedia (facts : MediaQuery)
 | signatureRules (facts : Signing)
 | returnDocuments (facts : TaxDocuments)
 | postAssessment (facts : FederalCorrection)
 deriving Repr,ToJson,FromJson
inductive Reply where
 | continuity (v : PreliminaryOutcome)
 | wordSense (v : WordUseOutcome)
 | titleTransition (v : FederalContinuityOutcome)
 | localProcedure (v : RevenueActionOutcome)
 | boardPlan (v : PublicBodyOutcome)
 | mandatedStudies (v : StudiesOutcome)
 | amendedState (v : ChangedFilingOutcome)
 | filingProfile (v : JointReadingOutcome)
 | partnerReport (v : PartnershipBill)
 | spousalReview (v : FilerReliefOutcome)
 | groupReview (v : GroupInquiryOutcome)
 | dutyReview (v : MandatoryReturnOutcome)
 | taxpayerDuty (v : StateFilerOutcome)
 | wageObligation (v : JointWageBill)
 | formContents (v : ReturnFormOutcome)
 | lastDay (v : FilingDatesOutcome)
 | serviceClock (v : ServiceTimeOutcome)
 | disasterTime (v : EmergencyPlanOutcome)
 | filingMedia (v : MediaQueryOutcome)
 | signatureRules (v : SigningOutcome)
 | returnDocuments (v : TaxDocumentsOutcome)
 | postAssessment (v : FederalCorrectionOutcome)
 deriving Repr,ToJson,DecidableEq
end TaxLaw.CodeConstructionLaw
