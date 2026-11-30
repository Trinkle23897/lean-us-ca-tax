import TaxLaw.PublicDebt
import TaxLaw.TaxProcedureDecisions
namespace TaxLaw.ReturnsAndCollectionLaw
open Lean
open TraderRights
deriving instance Repr, ToJson, FromJson for LocalRecords,Improper,ListedInfo

inductive SalesPrivacy where
  | release (actorAndBusinessOrReturnCovered listedPermitRegistrationOrSettlement : Bool)
  | localAgency (q : LocalRecords)
  | governor (order authorizesPublicRelease federalRecipient reciprocalArrangement
       mexicoRecipient formalEssentialExchangeLimitedByNationalityAndResidence : Bool)
  | unpaid (listedRepresentativeDirectlyInterested limitedToMeasurementAndUnpaidTaxInterestPenalties : Bool)
  | inspection (q : Improper)
  | preparer (coveredBusinessOrCompensation knowingOrReckless disclosure otherUse
       consentOrCompulsoryProcess otherLawAllows : Bool)
  | list (q : PublicRecord)
  | send (x : ListedInfo)
  | laterUse (receivedUnderSection administrationOfSameStatute publicLicensingAction494_5 : Bool)
  deriving Repr, ToJson, FromJson

inductive SalesPrivacyEffect where
  | noRuleHere | releaseForbidden
  | localAccess (mustAdmit mayCondition purposePermitted retentionBarred : Bool)
  | executiveOrder (mayExamine mayPublishWithinOrder : Bool)
  | limitedAccess
  | violation (withinPurpose misdemeanor notifyTaxpayer : Bool)
  | misdemeanorOnConvictionCostsPlusFineOrJailOrBoth (maximumDollars maximumMonths : Nat)
  | quarterlyList (obligations : ListResult)
  | mayTransmitIdentificationOnly | noTransmissionHere
  | permittedRecipientUse | barredEvenAfterOffice
  deriving Repr, DecidableEq, ToJson

def accessToRecords (k : String) : ProcedureRule SalesPrivacy SalesPrivacyEffect
  | .release restricted excepted => do
    guard (k=="7056")
    return ⟨restricted,excepted,.noRuleHere,.releaseForbidden,.noRuleHere⟩
  | .localAgency q => do
    guard (k=="7056")
    let retention := !q.authorizedOfficerEmployee && q.contractExpired
    return .onlyWhen true .noRuleHere
      (.localAccess (maySee q) q.boardBelievesDisclosureOrUseViolation
        q.localCollectionContractOrResolutionFunction retention)
  | .governor order publicity federal reciprocal mexico formal => do
    guard (k=="7056" && !(federal && mexico))
    let ok := order && (!federal || reciprocal) && (!mexico || formal)
    return .onlyWhen ok (.executiveOrder false false) (.executiveOrder true publicity)
  | .unpaid party limited => do
    guard (k=="7056")
    return .onlyWhen (party && limited) .noRuleHere .limitedAccess
  | .inspection q => do
    guard (k=="7056.5")
    let crime := q.willfulUnauthorizedInspectionOrUnwarrantedDisclosureOrUse
    guard (!(q.permittedByLaw && crime))
    let notify := q.known && q.chargedForInspectionOrDisclosure
    let purpose := q.permittedByLaw || q.administrationOfApplicableLaws
    return .onlyWhen crime (.violation purpose false false) (.violation purpose true notify)
  | .preparer business culpable shared misused process otherLaw => do
    guard (k=="7056.6")
    let banned := misused || (shared && !process)
    return ⟨business && culpable && banned,otherLaw,.noRuleHere,
      .misdemeanorOnConvictionCostsPlusFineOrJailOrBoth 1000 12,.noRuleHere⟩
  | .list q => do
    guard (k=="7063")
    return .onlyWhen true .noRuleHere (.quarterlyList (flags q))
  | .send x => do
    guard (k=="7057" || k=="7057.5")
    let purpose := if k="7057" then x.licensingAndPurpose494_5 else x.stateAgencyPurpose10295_4
    return .onlyWhen (x.actualList7063 && x.identificationFieldsOnly && purpose)
      .noTransmissionHere .mayTransmitIdentificationOnly
  | .laterUse obtained same licenseAction => do
    guard (k=="7057" || k=="7057.5")
    return ⟨obtained,same || (k=="7057" && licenseAction),.noRuleHere,
      .barredEvenAfterOffice,.permittedRecipientUse⟩

theorem disclosure_exception_limited :
  resolve (accessToRecords "7056.6") (.preparer true true true false true false)=some .noRuleHere ∧
  resolve (accessToRecords "7056.6") (.preparer true true true true true false)=
    some (.misdemeanorOnConvictionCostsPlusFineOrJailOrBoth 1000 12) ∧
  resolve (accessToRecords "7057") (.laterUse true false true)=some .permittedRecipientUse ∧
  resolve (accessToRecords "7057.5") (.laterUse true false true)=some .barredEvenAfterOffice :=
  by decide +kernel

def rank500 (elapsed : Nat) : PublicRecord :=
  ⟨true,500,10000001,91,false,false,false,some elapsed,false,false,false,false,false,false,false⟩

theorem anonymous_list_thresholds :
    (flags (rank500 30)).firstListRequired=false ∧
    (flags (rank500 31)).firstListRequired=true ∧
    (flags {rank500 31 with eligibleRank:=501}).firstListRequired=false ∧
    (flags {rank500 31 with filedForBankruptcy:=true}).firstListRequired=false ∧
    (flags {rank500 31 with alreadyListed:=true,deemedUncollectible:=true}).expediteRemovalBusinessDays=some 5 :=
    by decide +kernel

theorem purposes_and_boundaries (k : String) (x : SalesPrivacy) (v : SalesPrivacyEffect) :
    resolve (accessToRecords k) x=some v ↔ permits (accessToRecords k) x v :=
  prescribed_effect (accessToRecords k) x v
end TaxLaw.ReturnsAndCollectionLaw
