import TaxLaw.StateRetailTaxLayers
import TaxLaw.SpecialPermitRequirements
import TaxLaw.ExciseModifiedRates
import TaxLaw.CountyDisasterAccounts

namespace TaxLaw.StateProcedureLaw
open Lean CodeConstructionLaw RetailTransactionsLaw
open California (Date)
open California.Statute (plusDays)

def permitApplicationRows (src : String) (p : Applicant) : Plan RegionalEffect :=
  let a := licensing p
  ⟨src,[regionalRow p.seeksToSellHereAndNoPermitException
      "File a prescribed authenticated application for every place including names, locations, active seller statement and required information." ++
      seek (p.seeksToSellHereAndNoPermitException && (a.applicationsRequired == 0 ||
        !p.application.prescribedAuthenticatedIdentifyingActiveApplication)) "Verify all locations and authenticated forms.",
    regionalRow a.approvedElectronicMediaAllowed "Board-approved electronic filing allowed.",
    regionalRow true "Includes modem, magnetic media, optical disk, fax and telephone."]⟩

structure CityApplicant where
  intendsToSellLocally : Bool
  informationCollected : Bool
  boardReceived : Option Date
  moreInformationNeeded : Bool
  deriving Repr, ToJson, FromJson
def localityPermitRows (src : String) (p : CityApplicant) : Plan RegionalEffect :=
  let day := p.boardReceived.filter Date.valid
  let a := municipal ⟨p.intendsToSellLocally,false,p.informationCollected,day.map civilDay,p.moreInformationNeeded⟩
  let b := a.applicationAndNoticesIncluding7209
  let notice := regionalRow b
  let d := day.getD ⟨0,0,0⟩
  ⟨src,[regionalRow a.mayCollect "City or county may collect seller data." ++
      regionalRow a.mustTransmitInPrescribedFormat "Transmit in board-prescribed format after city and county association consultation.",
    notice "Information serves all three functions." ++ seek (p.boardReceived.isSome && !b) "Check receipt and collection.",
    notice "Preliminary application.",notice "Local seller notice.",notice "§7209 redistribution notice.",
    notice "Board decides permit issuance, acknowledges notices and copies submitting government.",
    dueOn (b && !p.moreInformationNeeded) (plusDays 30 d),dueOn (b && p.moreInformationNeeded) (plusDays 120 d),
    regionalRow a.mustConsultAndStandardize "Consult both associations. Standardize names and addresses for new and, where possible, current accounts.",
    regionalRow (!a.localCollectionOrTransmissionFeePermitted) "No local information collection or transmission fee."]⟩

inductive DenialMethod where
  | usps (sealed prepaid addressOfRecord depositedAtRegularFacility : Bool)
  | direct (personalOrBoardApproved deliveredToApplicant corporation listedOfficer : Bool)
  deriving Repr, ToJson, FromJson
def permitServed : DenialMethod → Bool
  | .usps s t a u => s && t && a && u
  | .direct approved direct corporate officer => approved && (direct || (corporate && officer))
def permitReview (p : PermitDenial × DenialMethod) : Option Refusal := do
  guard (p.1.applicant.writtenDenialEffectivelyServed.isNone || permitServed p.2)
  decideRefusal p.1
def refusalProcedureRows (src : String) (p : PermitDenial × DenialMethod) : Plan RegionalEffect :=
  let x := p.1.applicant
  let a := permitReview p
  let r := a.getD (refusalAt p.1)
  let service := a.isSome && r.reconsiderationDueStamp.isSome
  let row := regionalRow
  ⟨src,[row (Permits.outstanding x.own) "May refuse for applicant's outstanding final debt.",
    row (!x.individual && x.controllers22971.any Permits.outstanding) "May refuse for controlling person's final debt.",
    row (x.own.currentOn6832Plan || x.controllers22971.any (·.currentOn6832Plan))
      "Exclude compliant §6832 installment debt.",
    row r.maySeekRevocationAfterOwnDefault "May seek revocation following default.",
    row r.noticeRequiredOnDenial "Written denial required. Proper USPS deposit completes service without extension. Personal, listed officer or approved alternative delivery permitted." ++
      startsOn service (x.writtenDenialEffectivelyServed.getD p.1.noticeDated) ++
      seek a.isNone "Check denial, service and reconsideration evidence.",
    dueOn service (plusDays 30 p.1.noticeDated) ++ row (service && r.hearingByRight) "Written reconsideration entitles applicant to §6070 hearing." ++
      row (service && r.finalAfterPeriod) "Denial final upon expiration.",
    row r.mustConsiderCompromise "Consider compromise offers."]⟩

def predecessorPermitRows (src : String) (p : Permits.Predecessor) : Plan RegionalEffect :=
  let valid := p.transfer.valid && p.retainedUltimateBps ≤ 10000 &&
    p.debts.all (fun d => d.byTransferee.valid && d.byTransferee.stamp ≥ p.transfer.stamp)
  let liable := valid && p.failedToSurrender && p.knewOrShouldKnowPermitUsed
  ⟨src,[regionalRow liable "Predecessor liable for transferee's taxes, interest and penalties." ++
      regionalAmount valid (Permits.exposure p) ++ seek (!valid) "Check ownership, transfer and liability dates." ++
      [clause (liable && p.retainedUltimateBps < 8000) False (.quarters 4)],
    regionalRow (liable && p.retainedUltimateBps ≥ 8000) "Four-quarter limitation displaced.",
    regionalRow true "Look through entity to stockholders, bondholders, partners and other ownership interests."]⟩

def dormantPermitRows (src : String) (p : DormantSeller × Date × Observations) : Plan RegionalEffect :=
  let x := p.1
  let r := chargeForInactivity x
  let b := certificatePenalty x
  let first := scheduleDate (monthEndAfterQuarter x.reportingQuarterDay)
  let interest := monthlyAfterDue r.taxCents p.2.2 first p.2.1
  let dated := b && x.reportingQuarterDay.valid
  ⟨src,[regionalRow (!x.actuallyActive && x.holdsPermit) "Surrender permit immediately for cancellation. Board may revoke.",
    regionalRow b "Tax plus additional penalty and §6591.5 monthly interest through payment." ++
      regionalAmount b r.taxCents ++ regionalAmount b r.additionalPenaltyCents ++ startsOn dated first ++
      regionalAmount (dated && interest.isSome) (interest.getD 0) ++
      seek (b && (!dated || interest.isNone)) "Verify period, payment date and rate observations."]⟩
def refusedSeller (day : Nat) : PermitDenial × DenialMethod := (RetailTransactionsLaw.denial day,.usps true true true true)
theorem debt_plan_transfer_and_reconsideration :
    (permitReview (refusedSeller 2)).map (·.hearingByRight) = some true ∧
    (permitReview (refusedSeller 3)).map (·.finalAfterPeriod) = some true ∧
    permitReview (RetailTransactionsLaw.denial 3,.direct true false true false) = none ∧
    Permits.exposure (Permits.predecessor 7999) = 70000 ∧
    Permits.exposure (Permits.predecessor 8000) = 180000 := by decide +kernel

end TaxLaw.StateProcedureLaw
