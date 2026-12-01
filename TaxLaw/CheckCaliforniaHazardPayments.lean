import TaxLaw.CheckCaliforniaFeeNotices

namespace TaxLaw.CheckCalifornia.Amendment
open Lean StatutoryCheck California

inductive LiabilityBasis where
  | hsc25173_6a1 | hsc25174a1 | hsc25174_01a1 | hsc105310 | hsc25205_25a | otherPart22 | otherPart
  deriving Repr, DecidableEq, ToJson, FromJson

structure LiableAccount where
  basis : LiabilityBasis
  feeReportingPeriodEnd : Date
  administration : Date
  deriving Repr, ToJson, FromJson

def taxpayerRun (x : LiableAccount) : Outcome Bool :=
  let p := x.feeReportingPeriodEnd
  recordWhen (x.administration.year ≥ 2025) (p.valid && x.administration.valid) "Supply both dates." <|
    if x.administration.stamp ≥ 20260706 then x.basis != .otherPart
    else x.basis == .hsc105310 || (p.stamp ≤ 20220630 && x.basis == .hsc25205_25a) ||
      (p.year ≥ 2022 && [LiabilityBasis.hsc25173_6a1,.hsc25174a1,.hsc25174_01a1].contains x.basis)

def taxpayerLaw (x : LiableAccount) : Outcome Bool → Prop :=
  recordLaw (x.administration.year ≥ 2025) (x.administration.valid ∧ x.feeReportingPeriodEnd.valid)
    "Supply both dates." fun inDefinition => inDefinition ↔
     (x.basis ≠ .otherPart ∧ 20260706 ≤ x.administration.stamp) ∨
     (x.administration.stamp < 20260706 ∧
       (x.basis = .hsc105310 ∨ (x.basis = .hsc25205_25a ∧ x.feeReportingPeriodEnd.stamp ≤ 20220630) ∨
       ((x.basis = .hsc25174_01a1 ∨ x.basis = .hsc25173_6a1 ∨ x.basis = .hsc25174a1) ∧
         x.feeReportingPeriodEnd.year ≥ 2022)))

theorem taxpayer_agrees (x : LiableAccount) (y : Outcome Bool) : taxpayerRun x = y ↔ taxpayerLaw x y := by
  apply record_agrees
  · simp
  · simp [and_comm]
  · intro b
    rw [bool_equivalence _ b]
    simp
    grind

def liablePerson : Rule := rule taxpayerLaw taxpayerRun taxpayer_agrees
  ⟨.hsc25174a1,⟨2025,6,30⟩,⟨2025,8,1⟩⟩

structure Remittance where
  item : HazardAction
  cdtfaAverageMonthlyCents : Nat
  agencyApprovedElection : Bool
  remittingByElectronicTransfer : Bool
  articleTwoAssessment : Bool
  taxableCentsForThisReturnOrInstallment : Nat
  incorrectlyRemittedCents : Nat
  untimelyPaidCents : Nat
  untimelyReturnBaseAfterEarlierInstallmentsCents : Nat
  deriving Repr, ToJson, FromJson

structure RemittanceLiability where
  electronicTransferMandatory : Bool
  electronicTransferElected : Bool
  interestOnLatePaymentUnder6591_5 : Bool
  penaltyHundredthsOfCent : Nat
  applySeparate43155_01 : Bool
  deriving Repr, DecidableEq, ToJson

def careOfEFT (x : Remittance) : Bool :=
  x.remittingByElectronicTransfer || x.cdtfaAverageMonthlyCents ≥ 2000000 || x.agencyApprovedElection

def lateLiability (electronic : Bool) (x : Remittance) : RemittanceLiability :=
  let late := if x.articleTwoAssessment then 0 else x.untimelyPaidCents
  let required := decide (2000000 ≤ x.cdtfaAverageMonthlyCents)
  let elected := !required && x.agencyApprovedElection
  let wrongMethod := if electronic && (required || elected) then x.incorrectlyRemittedCents else 0
  let base := late + wrongMethod + x.untimelyReturnBaseAfterEarlierInstallmentsCents
  ⟨required, elected, late > 0, 10*(min base x.taxableCentsForThisReturnOrInstallment),
    electronic && specific x.item && x.remittingByElectronicTransfer⟩

def limitedPenalties (electronic : Bool) (x : Remittance) (a : RemittanceLiability) : Prop :=
  let late := if x.articleTwoAssessment then 0 else x.untimelyPaidCents
  let incorrect := if electronic ∧ (x.agencyApprovedElection ∨ x.cdtfaAverageMonthlyCents ≥ 2000000)
    then x.incorrectlyRemittedCents else 0
  (a.electronicTransferMandatory ↔ x.cdtfaAverageMonthlyCents ≥ 2000000) ∧
  (a.electronicTransferElected ↔ x.agencyApprovedElection ∧ x.cdtfaAverageMonthlyCents < 2000000) ∧
  (a.interestOnLatePaymentUnder6591_5 ↔ 0 < late) ∧
  a.penaltyHundredthsOfCent = min x.taxableCentsForThisReturnOrInstallment
    (x.untimelyReturnBaseAfterEarlierInstallmentsCents+incorrect+late)*10 ∧
  (a.applySeparate43155_01 ↔ x.remittingByElectronicTransfer ∧ separateSchedule x.item ∧ electronic)

theorem lateLiability_agrees (e : Bool) (x : Remittance) (a : RemittanceLiability) :
    lateLiability e x = a ↔ limitedPenalties e x a := by
  rcases a with ⟨m,l,i,c,p⟩
  unfold lateLiability limitedPenalties
  simp only [RemittanceLiability.mk.injEq,←specific_agrees]
  rw [bool_equivalence _ m,bool_equivalence _ l,bool_equivalence _ i,bool_equivalence _ p]
  simp
  grind

def eftReview :=
  "Check due and action dates, remittance amounts, approved EFT status, and any former-fee transition."

def verifiableEFT (e : Bool) (x : Remittance) :=
  let total := x.taxableCentsForThisReturnOrInstallment
  actionValid x.item && x.untimelyPaidCents ≤ total && x.incorrectlyRemittedCents ≤ total &&
  x.untimelyReturnBaseAfterEarlierInstallmentsCents ≤ total &&
  (!e || !specific x.item || x.item.charge != .former25205_5_2) &&
  (!x.remittingByElectronicTransfer || x.cdtfaAverageMonthlyCents ≥ 2000000 || x.agencyApprovedElection) &&
  (e || !careOfEFT x)

def paymentRun (e : Bool) (x : Remittance) : Outcome RemittanceLiability :=
  recordWhen (if e then careOfEFT x else !x.remittingByElectronicTransfer && !specific x.item)
    (verifiableEFT e x)
    eftReview (lateLiability e x)

def paymentLaw (e : Bool) (x : Remittance) : Outcome RemittanceLiability → Prop :=
  recordLaw ((e ∧ (x.cdtfaAverageMonthlyCents ≥ 2000000 ∨ x.agencyApprovedElection ∨
    x.remittingByElectronicTransfer)) ∨
    (¬e ∧ ¬separateSchedule x.item ∧ ¬x.remittingByElectronicTransfer))
    (verifiableEFT e x) eftReview (limitedPenalties e x)

theorem payment_agrees (e : Bool) (x : Remittance) (y : Outcome RemittanceLiability) :
    paymentRun e x = y ↔ paymentLaw e x y := by
  apply record_agrees
  · cases e <;> simp [careOfEFT,←specific_agrees] <;> grind
  · rfl
  · exact lateLiability_agrees e x

def examplePayment (e : Bool) : Remittance :=
  ⟨⟨if e then .hsc25205_5 else .other,⟨2025,2,28⟩,⟨2025,4,3⟩⟩,
    if e then 2000000 else 1999999, false,e,false,50000,0,10000,50000⟩

def payment (e : Bool) : Rule := rule (paymentLaw e) (paymentRun e) (payment_agrees e) (examplePayment e)

theorem ordinary_and_electronic_caps :
    paymentRun true (examplePayment true) = .ordinary ⟨true,false,true,500000,true⟩ ∧
    paymentRun false (examplePayment false) = .ordinary ⟨false,false,true,500000,false⟩ ∧
    paymentRun false (examplePayment true) = .outside := by decide +kernel

end TaxLaw.CheckCalifornia.Amendment
