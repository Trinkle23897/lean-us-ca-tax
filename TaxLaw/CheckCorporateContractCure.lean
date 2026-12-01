import TaxLaw.CheckCorporateReliefPeriod
import TaxLaw.CheckCorporateDefaultContracts
import TaxLaw.CheckCorporateCompanyRegistry

namespace TaxLaw.CheckCorporate
open Lean StatutoryCheck

open California (Date)

structure CureRequest where
  requested : ContractPeriod
  taxpayerOrEligibleTrust : Bool
  applicationInRequiredFormAndManner : Bool
  statesPeriod : Bool
  allRequiredReturnsFiled : Bool
  arrearsBesidesDailyPenaltyCents : Nat
  dailyPenaltyPaidCents : Nat
  approvalOfVDA19191 : Bool
  ftbSatisfiedAllTermsFulfilled : Bool
  ftbFoundVoidUnder19194 : Bool
  tender : Tender
  granted : Bool
  ftbDemandedPenalty : Bool
  relevantActOn : Date
  wasContract : Bool
  prohibitedCaliforniaRealtyDisposition23302d : Bool
  enteredDuringSuspensionByFTBNoticeToSecretary : Bool
  firstCompetentSuitOnSameClaim : Option Date
  rescindedByFinalCourtOrder : Bool
  deriving Repr, ToJson, FromJson

def fulfilledDisclosure (x : CureRequest) :=
  x.approvalOfVDA19191 && x.ftbSatisfiedAllTermsFulfilled && !x.ftbFoundVoidUnder19194

def DisclosureFulfilled (x : CureRequest) :=
  ¬x.ftbFoundVoidUnder19194 ∧ x.ftbSatisfiedAllTermsFulfilled ∧ x.approvalOfVDA19191

def curePrerequisites (x : CureRequest) :=
  x.taxpayerOrEligibleTrust && x.applicationInRequiredFormAndManner && x.statesPeriod &&
  firstDateForCure x.requested &&
  (fulfilledDisclosure x || acceptedTender x.tender ||
    (x.allRequiredReturnsFiled && x.arrearsBesidesDailyPenaltyCents == 0 &&
      x.dailyPenaltyPaidCents ≥ dailyChargeForCure x.requested))

def EligibleToCure (x : CureRequest) :=
  (DisclosureFulfilled x ∨ (x.arrearsBesidesDailyPenaltyCents = 0 ∧ x.allRequiredReturnsFiled ∧
      ∃ p, DailyPenalty x.requested p ∧ p ≤ x.dailyPenaltyPaidCents) ∨ SecuredDebt x.tender) ∧
    x.statesPeriod ∧ x.taxpayerOrEligibleTrust ∧ AllowableInterval x.requested ∧ x.applicationInRequiredFormAndManner

theorem payment_disclosure_or_security (x : CureRequest) : curePrerequisites x ↔ EligibleToCure x := by
  simp [EligibleToCure,curePrerequisites,DisclosureFulfilled,fulfilledDisclosure,←band_after_revivor,
        accepted_security,revival_changes_start]
  grind

def unrescinded (x : CureRequest) :=
  x.granted && !x.rescindedByFinalCourtOrder && !earlierLitigation x.firstCompetentSuitOnSameClaim &&
    x.requested.requestedBeginning.stamp ≤ x.relevantActOn.stamp &&
    x.relevantActOn.stamp ≤ x.requested.endsOnGrantDate.stamp &&
    (x.relevantActOn.stamp ≥ 19910101 || x.enteredDuringSuspensionByFTBNoticeToSecretary)

def CanRestore (x : CureRequest) :=
  (∀ d, x.firstCompetentSuitOnSameClaim = some d → 19900914 ≤ d.stamp) ∧
  (x.relevantActOn.stamp < 19910101 → x.enteredDuringSuspensionByFTBNoticeToSecretary) ∧
  x.requested.requestedBeginning.stamp ≤ x.relevantActOn.stamp ∧
  x.relevantActOn.stamp ≤ x.requested.endsOnGrantDate.stamp ∧ x.granted ∧ ¬x.rescindedByFinalCourtOrder

theorem preserved_old_rights (x : CureRequest) : unrescinded x ↔ CanRestore x := by
  cases h : x.firstCompetentSuitOnSameClaim <;> simp [unrescinded,CanRestore,earlierLitigation,h] <;> grind

structure CureAnswer where
  statutoryPenaltyForRequestedPeriodCents : Option Nat
  outstandingPenaltyPayableOnDemand : Nat
  entitledOnThisApplication : Bool
  securedTerms : PledgeObligations
  issueOrMailPeriodCertificateAsDirected : Option (Date × Date)
  certificatePublicPrimaFacieAndRecordableInAnyCounty : Bool
  enforceableByPartiesAndThirdPartiesAsIfNeverVoidable : Bool
  californiaRealtyTransferAsIfNeverBarred : Bool
  deriving Repr, ToJson, DecidableEq

def cureAnswer (x : CureRequest) : CureAnswer :=
  let p := x.requested
  let fee := dailyChargeForCure p
  let due := x.ftbDemandedPenalty && firstDateForCure p && !fulfilledDisclosure x
  ⟨if firstDateForCure p then some fee else none,
   if due then fee - x.dailyPenaltyPaidCents else 0,
   curePrerequisites x,securityDuties x.tender,
   if x.granted then some (p.requestedBeginning,p.endsOnGrantDate) else none,x.granted,
   x.wasContract && unrescinded x,x.prohibitedCaliforniaRealtyDisposition23302d && unrescinded x⟩

def PenaltyDemand (x : CureRequest) (v : CureAnswer) :=
  (¬AllowableInterval x.requested ∧ v.statutoryPenaltyForRequestedPeriodCents = none ∧
     v.outstandingPenaltyPayableOnDemand = 0) ∨
  (AllowableInterval x.requested ∧ ∃ c, DailyPenalty x.requested c ∧
     v.statutoryPenaltyForRequestedPeriodCents = some c ∧
     ((x.ftbDemandedPenalty ∧ ¬DisclosureFulfilled x ∧
       v.outstandingPenaltyPayableOnDemand + min c x.dailyPenaltyPaidCents = c) ∨
      ((¬x.ftbDemandedPenalty ∨ DisclosureFulfilled x) ∧ v.outstandingPenaltyPayableOnDemand = 0)))

def CuredActs (x : CureRequest) (v : CureAnswer) :=
  (v.enforceableByPartiesAndThirdPartiesAsIfNeverVoidable ↔ CanRestore x ∧ x.wasContract) ∧
  (v.californiaRealtyTransferAsIfNeverBarred ↔ CanRestore x ∧ x.prohibitedCaliforniaRealtyDisposition23302d) ∧
  v.certificatePublicPrimaFacieAndRecordableInAnyCounty = x.granted ∧
  v.issueOrMailPeriodCertificateAsDirected =
    (if x.granted then some (x.requested.requestedBeginning,x.requested.endsOnGrantDate) else none)

def RemedyForPeriod (x : CureRequest) (v : CureAnswer) :=
  (v.entitledOnThisApplication ↔ EligibleToCure x) ∧
  ConditionsOnSecuredApplication x.tender v.securedTerms ∧ PenaltyDemand x v ∧ CuredActs x v

theorem entire_period (x : CureRequest) (v : CureAnswer) :
    cureAnswer x = v ↔ RemedyForPeriod x v := by
  have vd : fulfilledDisclosure x ↔ DisclosureFulfilled x := by
    simp [fulfilledDisclosure, DisclosureFulfilled]; grind
  cases v
  simp only [RemedyForPeriod,PenaltyDemand,CuredActs,←payment_disclosure_or_security,←no_admission_or_release,
    ←revival_changes_start,←band_after_revivor,←preserved_old_rights,←vd]
  cases k : firstDateForCure x.requested <;> simp [cureAnswer,k] <;> grind (splits := 22)

def reliefDocuments (x : CureRequest) :=
  reliablePeriod x.requested && x.relevantActOn.valid && x.firstCompetentSuitOnSameClaim.all Date.valid &&
  (!x.granted || curePrerequisites x)

def cureDecision (x : CureRequest) :=
  if reliefDocuments x then some (cureAnswer x) else none

theorem relief_and_certificate (x : CureRequest) (v : CureAnswer) :
    cureDecision x = some v ↔ reliefDocuments x ∧ RemedyForPeriod x v := by
  simp [cureDecision,entire_period]

def bondCure : CureRequest :=
  ⟨fiveDayPetition,true,true,true,false,50000,0,false,false,false,⟨.bond,true⟩,true,true,
    ⟨2025,2,28⟩,true,true,true,none,false⟩

def reliefGaps := "核实期间、税额上限、最低额、证书日期及申请与批准记录的一致性"
def contractRelief := established reliefGaps relief_and_certificate bondCure

inductive SecuredApplication where
  | corporateRevival (x : RevivalRecord)
  | contractCure (x : CureRequest)
  deriving Repr, ToJson, FromJson

inductive SecuredResult where
  | revival (status : RegistryResult)
  | restoredContracts (relief : CureAnswer)
  deriving Repr,ToJson,DecidableEq

def underSecurity : SecuredApplication → Outcome SecuredResult
  | .corporateRevival x => identified .revival (finding reliefGaps (reviveRecord x))
  | .contractCure x => identified .restoredContracts (finding reliefGaps (cureDecision x))

def SecuredRoute (a : SecuredApplication) (y : Outcome SecuredResult) :=
  match a with
  | .corporateRevival x => Assigned SecuredResult.revival (Finding reliefGaps (fun v =>
      x.start.valid ∧ (∀ d, x.validCertificateIssuedOn = some d → d.valid ∧ x.start.stamp ≤ d.stamp) ∧
      Reinstatement x v)) y
  | .contractCure x => Assigned SecuredResult.restoredContracts (Finding reliefGaps (fun v =>
      reliefDocuments x ∧ RemedyForPeriod x v)) y

theorem replacement_of_prepayment (x : SecuredApplication) (y : Outcome SecuredResult) :
    underSecurity x = y ↔ SecuredRoute x y := by
  cases x with
  | corporateRevival q => exact assigned (found (public_revival q)) SecuredResult.revival y
  | contractCure q => exact assigned (found (relief_and_certificate q)) SecuredResult.restoredContracts y

def securedCertificate := rule SecuredRoute underSecurity replacement_of_prepayment (.contractCure bondCure)

theorem final_order_not_reopened :
    (cureAnswer bondCure).californiaRealtyTransferAsIfNeverBarred ∧
    ¬(cureAnswer {bondCure with rescindedByFinalCourtOrder := true}).californiaRealtyTransferAsIfNeverBarred ∧
    (cureAnswer bondCure).outstandingPenaltyPayableOnDemand = 80000 := by decide +kernel
end TaxLaw.CheckCorporate
