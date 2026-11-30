import TaxLaw.SingleRuleBinding
import TaxLaw.ConstructionFuel
import TaxLaw.DieselVendor
import TaxLaw.ExciseActions
import TaxLaw.PurchaserExposure
import TaxLaw.RefundHearing
import TaxLaw.ResoldProceeds
import TaxLaw.SpecialDeadlines

namespace TaxLaw.SingleDecisionsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

inductive RecordedCollectionQuestion where
  | serviceCA11475 («ordinary» : Bool) («clerkOrAgent» : Bool) («registeredToOffice» : Bool)
  | enforceCA11524 («successorObligated» : Bool) («purchaseNotified» : Date) («servedOn» : Date)
  | clearanceCA38563 («paid» : Bool) («secured» : Bool)
  | enforceCA38564 («successorObligated» : Bool) («purchaseNotified» : Date) («servedOn» : Date)
  | enforceCA46454 («successorObligated» : Bool) («purchaseNotified» : Date) («servedOn» : Date)
  | enforceCA60474 («successorObligated» : Bool) («purchaseNotified» : Date) («servedOn» : Date)
  | securityDepositCA7916 («certifiedDebt» : Nat) («available» : Nat) («salePrice» : Nat) («quoted» : Option Nat)
  | notifyCA7956 («ceases» : Date) («sentWritten» : Option Date)
  | identifyCA7957 («statedDate» : Bool) («saleOrTransfer» : Bool) («purchaserNameAndAddress» : Bool)
  | accelerateCA7958 («exitDate» : Date) («already» : Nat) («future» : Nat)
  | enforceCA9024 («successorObligated» : Bool) («purchaseNotified» : Date) («servedOn» : Date)
  | noInjunctionCA11571 («againstStateOrOfficer» : Bool) («barsCollection» : Bool)
  | assignmentCA11577 («assignee» : Bool) («acquiredBusiness» : Bool) («deemedActualPayer» : Bool)
  | specificGroundsCA30363 («inWriting» : Bool) («grounds» : Bool)
  | assignmentCA30407 («assignee» : Bool) («acquiredBusiness» : Bool) («deemedActualPayer» : Bool)
  | noInjunctionCA32411 («againstStateOrOfficer» : Bool) («barsCollection» : Bool)
  | assignmentCA32418 («assignee» : Bool) («acquiredBusiness» : Bool) («deemedActualPayer» : Bool)
  | noInjunctionCA38611 («againstStateOrOfficer» : Bool) («barsCollection» : Bool)
  | noInjunctionCA40125 («againstStateOrOfficer» : Bool) («barsCollection» : Bool)
  | noInjunctionCA41108 («againstStateOrOfficer» : Bool) («barsCollection» : Bool)
  | specificGroundsCA46503 («inWriting» : Bool) («grounds» : Bool)
  | invoiceCA60502_1 («includedInPrice» : Bool) («separatelyInvoiced» : Bool)
  | taxBusCA60502_2 («exemptOrRefundedGallonsUsed» : Nat)
  | misuseCA60503_1 («certified» : Bool) («soldOrDiverted» : Bool) («tax» : Nat) («penalty» : Nat) («interest» : Nat)
  | dyeCA60504 («visible» : Bool) («deMinimis» : Bool)
  | payCA60505 («validClaim» : Bool) («originalOrAllowedProof» : Bool) («noOriginal» : Bool) («electronicLinkedOriginalShipping» : Bool) («tax» : Nat)
  | authenticatedCA60505_5 («approvedMedium» : Bool) («prescribedAuthentication» : Bool)
  | threeYearsCA60507 («purchase» : Date) («invoiceLater» : Option Date) («submitted» : Date)
  | insteadCA60508 («eligibleClaim» : Bool) («eligibleTaxpayer» : Bool) («authorizedRefundAsCredit» : Bool) («amount» : Nat)
  | insteadCA60508_3 («eligibleClaim» : Bool) («eligibleTaxpayer» : Bool) («authorizedRefundAsCredit» : Bool) («amount» : Nat)
  | noInjunctionCA60541 («againstStateOrOfficer» : Bool) («barsCollection» : Bool)
  | agricultureCA8101_1 («usda» : Bool) («permissionAndPayment» : Bool)
  | noAircraftCA8101_5 («fuelPropelsAircraftHere» : Bool)
  | boatsCA8101_7 («propelsVesselInState» : Bool) («operatedByOwner» : Bool) («privateOwnedOrControlled» : Bool)
  | payCA8103 («validClaim» : Bool) («originalOrAllowedProof» : Bool) («noOriginal» : Bool) («electronicLinkedOriginalShipping» : Bool) («tax» : Nat)
  | felonyCA8103_5 («willful» : Bool) («signedOrMade» : Bool) («disbeliefMaterial» : Bool)
  deriving Repr, ToJson, FromJson

def recordedCollectionPlan : RecordedCollectionQuestion → Plan Finding
  | .serviceCA11475 a0 a1 a2 =>
    let d : SourceReading.Decision Bool := ExciseSecurity.service_11475.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2))
    ⟨"11475",[[predicate d]]⟩
  | .enforceCA11524 a0 a1 a2 =>
    let d : SourceReading.Decision (Bool × String) := ExciseSecurity.enforce_11524.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2))
    ⟨"11524",[[computed d]]⟩
  | .clearanceCA38563 a0 a1 =>
    let d : SourceReading.Decision (Bool × String) := ExciseSecurity.clearance_38563.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"38563",[[computed d]]⟩
  | .enforceCA38564 a0 a1 a2 =>
    let d : SourceReading.Decision (Bool × String) := ExciseSecurity.enforce_38564.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2))
    ⟨"38564",[[computed d]]⟩
  | .enforceCA46454 a0 a1 a2 =>
    let d : SourceReading.Decision (Bool × String) := ExciseSecurity.enforce_46454.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2))
    ⟨"46454",[[computed d]]⟩
  | .enforceCA60474 a0 a1 a2 =>
    let d : SourceReading.Decision (Bool × String) := ExciseSecurity.enforce_60474.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2))
    ⟨"60474",[[computed d]]⟩
  | .securityDepositCA7916 a0 a1 a2 a3 =>
    let d : SourceReading.Decision (Nat × Bool) := ExciseSecurity.securityDeposit_7916.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2,a3))
    ⟨"7916",[[computed d]]⟩
  | .notifyCA7956 a0 a1 =>
    let d : SourceReading.Decision Bool := ExciseSecurity.notify_7956.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"7956",[[predicate d]]⟩
  | .identifyCA7957 a0 a1 a2 =>
    let d : SourceReading.Decision Bool := ExciseSecurity.identify_7957.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2))
    ⟨"7957",[[predicate d]]⟩
  | .accelerateCA7958 a0 a1 a2 =>
    let d : SourceReading.Decision (Date × Nat × String) := ExciseSecurity.accelerate_7958.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2))
    ⟨"7958",[[computed d]]⟩
  | .enforceCA9024 a0 a1 a2 =>
    let d : SourceReading.Decision (Bool × String) := ExciseSecurity.enforce_9024.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2))
    ⟨"9024",[[computed d]]⟩
  | .noInjunctionCA11571 a0 a1 =>
    let d : SourceReading.Decision Bool := ExciseReimbursement.noInjunction_11571.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"11571",[[predicate d]]⟩
  | .assignmentCA11577 a0 a1 a2 =>
    let d : SourceReading.Decision Bool := ExciseReimbursement.assignment_11577.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2))
    ⟨"11577",[[predicate d]]⟩
  | .specificGroundsCA30363 a0 a1 =>
    let d : SourceReading.Decision Bool := ExciseReimbursement.specificGrounds_30363.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"30363",[[predicate d]]⟩
  | .assignmentCA30407 a0 a1 a2 =>
    let d : SourceReading.Decision Bool := ExciseReimbursement.assignment_30407.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2))
    ⟨"30407",[[predicate d]]⟩
  | .noInjunctionCA32411 a0 a1 =>
    let d : SourceReading.Decision Bool := ExciseReimbursement.noInjunction_32411.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"32411",[[predicate d]]⟩
  | .assignmentCA32418 a0 a1 a2 =>
    let d : SourceReading.Decision Bool := ExciseReimbursement.assignment_32418.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2))
    ⟨"32418",[[predicate d]]⟩
  | .noInjunctionCA38611 a0 a1 =>
    let d : SourceReading.Decision Bool := ExciseReimbursement.noInjunction_38611.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"38611",[[predicate d]]⟩
  | .noInjunctionCA40125 a0 a1 =>
    let d : SourceReading.Decision Bool := ExciseReimbursement.noInjunction_40125.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"40125",[[predicate d]]⟩
  | .noInjunctionCA41108 a0 a1 =>
    let d : SourceReading.Decision Bool := ExciseReimbursement.noInjunction_41108.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"41108",[[predicate d]]⟩
  | .specificGroundsCA46503 a0 a1 =>
    let d : SourceReading.Decision Bool := ExciseReimbursement.specificGrounds_46503.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"46503",[[predicate d]]⟩
  | .invoiceCA60502_1 a0 a1 =>
    let d : SourceReading.Decision Bool := ExciseReimbursement.invoice_60502_1.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"60502.1",[[predicate d]]⟩
  | .taxBusCA60502_2 a0 =>
    let d : SourceReading.Decision Nat := ExciseReimbursement.taxBus_60502_2.rule.run (SourceReading.Subject.mk (some true) a0)
    ⟨"60502.2",[[computed d]]⟩
  | .misuseCA60503_1 a0 a1 a2 a3 a4 =>
    let d : SourceReading.Decision Nat := ExciseReimbursement.misuse_60503_1.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2,a3,a4))
    ⟨"60503.1",[alternative d (a0 && a1) (a2+a3+a4) (0) rfl]⟩
  | .dyeCA60504 a0 a1 =>
    let d : SourceReading.Decision Bool := ExciseReimbursement.dye_60504.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"60504",[[qualified d (a0) a1 rfl]]⟩
  | .payCA60505 a0 a1 a2 a3 a4 =>
    let d : SourceReading.Decision Nat := ExciseReimbursement.pay_60505.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2,a3,a4))
    ⟨"60505",[alternative d (a0 && (a1 || (a2 && a3))) (a4) (0) rfl]⟩
  | .authenticatedCA60505_5 a0 a1 =>
    let d : SourceReading.Decision Bool := ExciseReimbursement.authenticated_60505_5.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"60505.5",[[predicate d]]⟩
  | .threeYearsCA60507 a0 a1 a2 =>
    let d : SourceReading.Decision Bool := ExciseReimbursement.threeYears_60507.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2))
    ⟨"60507",[[predicate d]]⟩
  | .insteadCA60508 a0 a1 a2 a3 =>
    let d : SourceReading.Decision (Nat × Nat) := ExciseReimbursement.instead_60508.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2,a3))
    ⟨"60508",[[computed d]]⟩
  | .insteadCA60508_3 a0 a1 a2 a3 =>
    let d : SourceReading.Decision (Nat × Nat) := ExciseReimbursement.instead_60508_3.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2,a3))
    ⟨"60508.3",[[computed d]]⟩
  | .noInjunctionCA60541 a0 a1 =>
    let d : SourceReading.Decision Bool := ExciseReimbursement.noInjunction_60541.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"60541",[[predicate d]]⟩
  | .agricultureCA8101_1 a0 a1 =>
    let d : SourceReading.Decision Bool := ExciseReimbursement.agriculture_8101_1.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"8101.1",[[predicate d]]⟩
  | .noAircraftCA8101_5 a0 =>
    let d : SourceReading.Decision Bool := ExciseReimbursement.noAircraft_8101_5.rule.run (SourceReading.Subject.mk (some true) a0)
    ⟨"8101.5",[[predicate d]]⟩
  | .boatsCA8101_7 a0 a1 a2 =>
    let d : SourceReading.Decision Bool := ExciseReimbursement.boats_8101_7.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2))
    ⟨"8101.7",[[implication d a0 ((a1 && a2)) rfl]]⟩
  | .payCA8103 a0 a1 a2 a3 a4 =>
    let d : SourceReading.Decision Nat := ExciseReimbursement.pay_8103.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2,a3,a4))
    ⟨"8103",[alternative d (a0 && (a1 || (a2 && a3))) (a4) (0) rfl]⟩
  | .felonyCA8103_5 a0 a1 a2 =>
    let d : SourceReading.Decision Bool := ExciseReimbursement.felony_8103_5.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2))
    ⟨"8103.5",[[predicate d]]⟩

def recordedCollectionRule := readPlan recordedCollectionPlan
theorem recordedCollection_cases (k : String) (x : RecordedCollectionQuestion) (v : Judgments Finding) :
    resolve (recordedCollectionRule k) x = some v ↔ permits (recordedCollectionRule k) x v :=
  prescribed_effect _ _ _
end TaxLaw.SingleDecisionsLaw
