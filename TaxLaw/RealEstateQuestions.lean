import TaxLaw.RealEstateTexts
import TaxLaw.LienDateValues
import TaxLaw.LandOrGoods
import TaxLaw.ChangingALandInterest
import TaxLaw.SaleBySurvivingCotenant
import TaxLaw.EntityHeldRealty
import TaxLaw.LateOwnershipStatement
import TaxLaw.MarinasAndTenantParks
import TaxLaw.ChangingTheBaseYear
import TaxLaw.AddedOrOnlyRestored
import TaxLaw.SupplementAuthority
import TaxLaw.SupplementalExemptionClocks
import TaxLaw.EnrollmentAndSmallBills
import TaxLaw.SupplementalAppeals
import TaxLaw.SupplementalDefault
import TaxLaw.DistributingSupplementalLevy
import TaxLaw.LocalValuationChallenge
import TaxLaw.AssetsSoldAsAUnit
import TaxLaw.TaxesAtDefault
import TaxLaw.HousingOnPublicGround
import TaxLaw.FranchisesAndPublicLeases
import TaxLaw.CountyAppealEvidence
import TaxLaw.CountyRecordsAndAuthority
import TaxLaw.DisasterRollsInOriginalYears
import TaxLaw.DisasterCountyAssistance
import TaxLaw.CreditsOfAnAlien
import TaxLaw.PaymentsFromForeignSellers
import TaxLaw.InterestsHeldThroughPartners
import TaxLaw.ForeignSourceAndMortgageInterest
import TaxLaw.PropertyInATerritory
import TaxLaw.ForeclosureAndCancellation
namespace TaxLaw.RealEstateLaw
open Lean
open TaxLaw.ReturnsAndCollectionLaw (resolve permits Resolution casesFor resolve_by_cases prescribed_effect)
set_option maxHeartbeats 6700000
inductive Question where
 | enterBase (facts : RollFacts)
 | initialValue (facts : ValuationIssue)
 | definedTerm (facts : Definition)
 | lienCalendar (facts : YearCheck)
 | rollPart (facts : RollIssue)
 | realtyChange (facts : InterestEvent)
 | portion (facts : Deeds)
 | survivingOwner (facts : Coresidents)
 | reportDeed (facts : DispositionRecord)
 | afterSupplement (facts : Reappraised)
 | inheritedClosing (facts : InheritedSale)
 | entityProperty (facts : Holdings)
 | countyNotice (facts : LocalNotice)
 | missedNotice (facts : MissingReport)
 | residentsBuy (facts : SiteSale)
 | historicalBase (facts : OldRoll)
 | newImprovement (facts : ImprovementEvent)
 | supplemental (facts : SupplementalTest)
 | claimTiming (facts : ClaimRecord)
 | realBilling (facts : BillingTest)
 | appealSupplement (facts : NoticePoint)
 | rollDefault (facts : AfterLevy)
 | supplementFunds (facts : LevyFunds)
 | reviewHouse (facts : Objection)
 | foreignPayments (facts : CashHeld)
 | directIndividualSale (facts : NonresidentSale)
 | assetsInPurchase (facts : MixedAssets)
 | lienPoint (facts : LienPoint)
 | publicPossession (facts : PossessionRequest)
 | leaseAssess (facts : LeaseTest)
 | hearingCalendar (facts : FilingProcedure)
 | realRegistry (facts : RecordTask)
 | stormClaim (facts : OldDisaster)
 | countyDisaster (facts : DisasterAccounts)
 | alienAmounts (facts : BenefitTest)
 | partnerRealty (facts : PartnerPayments)
 | paymentsAbroad (facts : SourcePayment)
 | territoryTax (facts : IslandPoint)
 | mortgageNotice (facts : AnnualMortgage)
 | borrowingEvent (facts : NoticeRequest)
 | basisMessages (facts : BasisQuery)
 deriving Repr,ToJson,FromJson
inductive Reply where
 | enterBase (v : (Option BaseYear.Entry))
 | initialValue (v : BaseResult)
 | definedTerm (v : Defined)
 | lienCalendar (v : CalendarAnswer)
 | rollPart (v : Enrollment)
 | realtyChange (v : TransferFinding)
 | portion (v : PortionRule)
 | survivingOwner (v : CotenantOrder)
 | reportDeed (v : Reporting)
 | afterSupplement (v : (Option (California.Date × Nat)))
 | inheritedClosing (v : PropertyAndSale)
 | entityProperty (v : TitleOrder)
 | countyNotice (v : Statement)
 | missedNotice (v : Compliance)
 | residentsBuy (v : TenantTreatment)
 | historicalBase (v : ProtectedRoll)
 | newImprovement (v : ProjectResult)
 | supplemental (v : SupplementalEffect)
 | claimTiming (v : ExemptionDecision)
 | realBilling (v : BillingResult)
 | appealSupplement (v : NoticeDuty)
 | rollDefault (v : Liability)
 | supplementFunds (v : Destination)
 | reviewHouse (v : Reviewable)
 | foreignPayments (v : HoldingDuty)
 | directIndividualSale (v : SettledSale)
 | assetsInPurchase (v : AssetValue)
 | lienPoint (v : LienConclusion)
 | publicPossession (v : InterestFinding)
 | leaseAssess (v : LeaseResult)
 | hearingCalendar (v : FilingPower)
 | realRegistry (v : RecordEffect)
 | stormClaim (v : ReliefYears)
 | countyDisaster (v : FiscalAssistance)
 | alienAmounts (v : BenefitResult)
 | partnerRealty (v : PartnerBalances)
 | paymentsAbroad (v : ReceiptResult)
 | territoryTax (v : IslandDecision)
 | mortgageNotice (v : MortgageNotice)
 | borrowingEvent (v : NoticeOutcome)
 | basisMessages (v : BasisRequirement)
 deriving Repr,ToJson,DecidableEq
end TaxLaw.RealEstateLaw
