import TaxLaw.CheckCorporateRevivorApplication

namespace TaxLaw.CheckCorporate
open Lean StatutoryCheck

open California (Date)

structure RevivalRecord where
  application : RevivorPetition
  start : Date
  validCertificateIssuedOn : Option Date
  suspensionWasFTBError : Bool
  errorInMailingOrOriginalComplianceFindingOf60DayDemand : Bool
  deriving Repr,ToJson,FromJson

structure RegistryResult where
  routesBeforeApproval : CertificateRoutes
  security : PledgeObligations
  restoredAsIfNeverSuspended : Bool
  effectiveReinstatement : Option Date
  transmitNameAndNumberToSecretary : Bool
  publicNameNumberFactAndEffectiveDate : Bool
  preserveAccruedRightsAllowSeparateCureOfUnrescindedContracts : Bool
  certificatePrimaFacieRecordableInAnyCounty : Bool
  publishRevisedSixtyDayConclusions : Bool
  deriving Repr,DecidableEq,ToJson

def publicStatus (x : RevivalRecord) : RegistryResult :=
  let issued := x.validCertificateIssuedOn.isSome
  let error := x.suspensionWasFTBError
  ⟨routes x.application, securityDuties x.application.tender,issued && error,
    if issued && error then some x.start else x.validCertificateIssuedOn,issued,issued,issued,
    issued,x.errorInMailingOrOriginalComplianceFindingOf60DayDemand⟩

def Reinstatement (x : RevivalRecord) (v : RegistryResult) :=
  AvailableRoutes x.application v.routesBeforeApproval ∧
  ConditionsOnSecuredApplication x.application.tender v.security ∧
  v.publishRevisedSixtyDayConclusions = x.errorInMailingOrOriginalComplianceFindingOf60DayDemand ∧
  ((x.validCertificateIssuedOn = none ∧ ¬v.restoredAsIfNeverSuspended ∧ v.effectiveReinstatement = none ∧
    ¬v.transmitNameAndNumberToSecretary ∧ ¬v.publicNameNumberFactAndEffectiveDate ∧
    ¬v.certificatePrimaFacieRecordableInAnyCounty ∧
    ¬v.preserveAccruedRightsAllowSeparateCureOfUnrescindedContracts) ∨
   ∃ d, x.validCertificateIssuedOn = some d ∧ v.transmitNameAndNumberToSecretary ∧
     v.publicNameNumberFactAndEffectiveDate ∧ v.certificatePrimaFacieRecordableInAnyCounty ∧
     v.preserveAccruedRightsAllowSeparateCureOfUnrescindedContracts ∧
     ((x.suspensionWasFTBError ∧ v.restoredAsIfNeverSuspended ∧ v.effectiveReinstatement = some x.start) ∨
      (¬x.suspensionWasFTBError ∧ ¬v.restoredAsIfNeverSuspended ∧ v.effectiveReinstatement = some d)))

theorem erroneous_or_prospective (x : RevivalRecord) (v : RegistryResult) :
    publicStatus x = v ↔ Reinstatement x v := by
  cases v
  cases h : x.validCertificateIssuedOn <;> cases p : x.suspensionWasFTBError <;>
    simp [publicStatus,Reinstatement,←conditions_for_revival,←no_admission_or_release,h,p] <;> grind

def reviveRecord (x : RevivalRecord) :=
  if x.start.valid && x.validCertificateIssuedOn.all (fun d => d.valid && x.start.stamp ≤ d.stamp)
  then some (publicStatus x) else none

theorem public_revival (x : RevivalRecord) (v : RegistryResult) :
    reviveRecord x = some v ↔
      x.start.valid ∧ (∀ d, x.validCertificateIssuedOn = some d → d.valid ∧ x.start.stamp ≤ d.stamp) ∧
      Reinstatement x v := by
  cases h : x.validCertificateIssuedOn <;> simp [reviveRecord,erroneous_or_prospective,h,and_assoc]

def grantApprovedOnBond : RevivalRecord :=
  ⟨{collectionPetition with tender := ⟨.bond,true⟩,returnsUnfiled := 2},
    ⟨2024,9,15⟩,some ⟨2025,10,15⟩,false,true⟩

def reviveRule := established "核实停止和有效恢复证的日期" public_revival grantApprovedOnBond

theorem demand_error_is_separate :
    (publicStatus grantApprovedOnBond).effectiveReinstatement = some ⟨2025,10,15⟩ ∧
    (publicStatus {grantApprovedOnBond with suspensionWasFTBError := true}).preserveAccruedRightsAllowSeparateCureOfUnrescindedContracts ∧
    (publicStatus {grantApprovedOnBond with suspensionWasFTBError := true}).effectiveReinstatement =
       some ⟨2024,9,15⟩ := by decide +kernel

structure SuspensionCertificate where
  ftbSuspensionOrForfeitureCertificate : Bool
  statesTaxLiabilityNotice : Bool
  statesRequiredReturnNotice : Bool
  statesUnpaid : Bool
  statesUnfiled : Bool
  deriving Repr,ToJson,FromJson

def statusProof (x : SuspensionCertificate) :=
  x.ftbSuspensionOrForfeitureCertificate &&
    ((x.statesUnpaid && x.statesTaxLiabilityNotice) || (x.statesUnfiled && x.statesRequiredReturnNotice))

theorem prima_facie_default (x : SuspensionCertificate) (v : Bool) :
    some (statusProof x) = some v ↔ (v ↔
      (x.ftbSuspensionOrForfeitureCertificate ∧ x.statesRequiredReturnNotice ∧ x.statesUnfiled) ∨
      (x.ftbSuspensionOrForfeitureCertificate ∧ x.statesTaxLiabilityNotice ∧ x.statesUnpaid)) := by
  simp [statusProof]
  grind

def defaultProofRule := established "FTB 证明" prima_facie_default ⟨true,true,false,true,false⟩

structure LetterRequest where
  verifyCaliforniaBusinessStatus : Bool
  reasonableDepartmentCost : Nat
  letterFeesReceived : Nat
  deriving Repr,ToJson,FromJson

structure StandingFees where
  mayIssueAtReasonableCost : Option Nat
  reimbursementDepositedInGeneralFund : Nat
  deriving Repr,ToJson,DecidableEq

def verificationLetter (x : LetterRequest) : StandingFees :=
  ⟨if x.verifyCaliforniaBusinessStatus then some x.reasonableDepartmentCost else none,x.letterFeesReceived⟩

theorem letter_fee_treasury (x : LetterRequest) (v : StandingFees) :
    some (verificationLetter x) = some v ↔
     ((x.verifyCaliforniaBusinessStatus ∧ v.mayIssueAtReasonableCost = some x.reasonableDepartmentCost) ∨
      (¬x.verifyCaliforniaBusinessStatus ∧ v.mayIssueAtReasonableCost = none)) ∧
      v.reimbursementDepositedInGeneralFund = x.letterFeesReceived := by
  cases v
  simp [verificationLetter]
  grind

def goodStandingRule := established "良好存续证明收费" letter_fee_treasury ⟨true,2500,2500⟩
end TaxLaw.CheckCorporate
