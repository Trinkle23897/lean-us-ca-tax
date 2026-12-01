import TaxLaw.CheckCaliforniaCalendarPowers

namespace TaxLaw.CheckCalifornia.Recent
open Lean StatutoryCheck

open California (Date)

structure Insurer where
  insurerOrSurplusLineBroker : Bool
  assessedIllegally : Bool
  boardFoundDuplicateOrErroneousOrIllegalCollectionOrComputation : Bool
  amountAssessedOrCollectedCents : Nat
  legallyDueCents : Nat
  controllerReceivedCertification : Bool
  otherPartAmountsDueAtReceiptCents : Nat
  deriving Repr, ToJson, FromJson

structure Relief where
  boardMustRecordAndCertifyExcessAndIdentity : Bool
  excessCents : Nat
  authorizeCancellationOnBothRecordsAndMailNotice : Bool
  certifyToControllerForCreditOrRefund : Bool
  creditAtReceiptCents : Nat
  refundAtReceiptCents : Nat
  publicRecordDaysAfterEffectiveDateAtLeast : Nat
  deriving Repr, DecidableEq, ToJson

def boardPayment (cancel : Bool) (x : Insurer) : Outcome Relief :=
  let here := if cancel then x.assessedIllegally
    else x.boardFoundDuplicateOrErroneousOrIllegalCollectionOrComputation
  let excess := x.amountAssessedOrCollectedCents - x.legallyDueCents
  let pay := if !cancel && x.controllerReceivedCertification then excess else 0
  ordinaryWhen (x.insurerOrSurplusLineBroker && here)
    ⟨true,excess,cancel,!cancel,min pay x.otherPartAmountsDueAtReceiptCents,
      pay - x.otherPartAmountsDueAtReceiptCents,if excess > 5000000 then 10 else 0⟩

def insurerLaw (cancel : Bool) (x : Insurer) : Outcome Relief → Prop :=
  effectLaw (((cancel ∧ x.assessedIllegally) ∨
    (¬cancel ∧ x.boardFoundDuplicateOrErroneousOrIllegalCollectionOrComputation)) ∧
    x.insurerOrSurplusLineBroker) fun r =>
    r.boardMustRecordAndCertifyExcessAndIdentity ∧
    r.excessCents = x.amountAssessedOrCollectedCents - x.legallyDueCents ∧
    r.authorizeCancellationOnBothRecordsAndMailNotice = cancel ∧
    (r.certifyToControllerForCreditOrRefund ↔ ¬cancel) ∧
    r.creditAtReceiptCents ≤ x.otherPartAmountsDueAtReceiptCents ∧
    (r.refundAtReceiptCents ≠ 0 → r.creditAtReceiptCents = x.otherPartAmountsDueAtReceiptCents) ∧
    r.creditAtReceiptCents + r.refundAtReceiptCents =
      (if x.controllerReceivedCertification ∧ ¬cancel then r.excessCents else 0) ∧
    ((r.excessCents ≤ 5000000 ∧ r.publicRecordDaysAfterEffectiveDateAtLeast = 0) ∨
     (r.excessCents ≥ 5000001 ∧ r.publicRecordDaysAfterEffectiveDateAtLeast = 10))

theorem insurance_agrees (c : Bool) (x : Insurer) (y : Outcome Relief) :
    boardPayment c x = y ↔ insurerLaw c x y := by
  apply effect_agrees
  · cases c <;> simp [and_comm]
  · rintro ⟨b,e,a,n,p,r,t⟩
    cases c <;> simp <;> grind

def insurerBill : Insurer := ⟨true,true,true,7000000,2000000,true,150000⟩
def insurance (cancel : Bool) : Rule :=
  rule (insurerLaw cancel) (boardPayment cancel) (insurance_agrees cancel) insurerBill

theorem last_cent_and_priority :
    boardPayment false insurerBill = .ordinary ⟨true,5000000,false,true,150000,4850000,0⟩ ∧
    boardPayment true {insurerBill with legallyDueCents := 1999999} =
      .ordinary ⟨true,5000001,true,false,0,0,10⟩ := by decide +kernel

structure CarrierMonth where
  caSaleMonth : Date
  aboardBoatTrainOrPlane : Bool
  commonCarrier : Bool
  licensedToSellAboard : Bool
  atMostProofWineGallons : Nat
  overProofWineGallons : Nat
  nonliquidThrough50WeightPercentOunces : Nat
  nonliquidAbove50WeightPercentOunces : Nat
  unitsPerGallonOrOunce : Nat
  deriving Repr, ToJson, FromJson

structure Manifest where
  electronicReportAndPaymentDue : Date
  exciseCentsNumerator : Nat
  additionalLiquid32220CentsNumerator : Nat
  denominator : Nat
  deriving Repr, DecidableEq, ToJson

def monthRun (x : CarrierMonth) : Outcome Manifest :=
  let liquid := x.atMostProofWineGallons + 2*x.overProofWineGallons
  let solid := x.nonliquidThrough50WeightPercentOunces + 2*x.nonliquidAbove50WeightPercentOunces
  recordWhen (x.caSaleMonth.year == 2025 && x.aboardBoatTrainOrPlane && (x.commonCarrier || x.licensedToSellAboard))
    (x.caSaleMonth.valid && x.unitsPerGallonOrOunce > 0) "Supply a valid month and quantity scale."
    ⟨Procedure.months {x.caSaleMonth with day := 1} 2,200*liquid+2*solid,130*liquid,x.unitsPerGallonOrOunce⟩

def monthLaw (x : CarrierMonth) : Outcome Manifest → Prop :=
  recordLaw ((x.licensedToSellAboard ∨ x.commonCarrier) ∧ x.aboardBoatTrainOrPlane ∧ x.caSaleMonth.year = 2025)
    (x.unitsPerGallonOrOunce ≠ 0 ∧ x.caSaleMonth.valid) "Supply a valid month and quantity scale." fun v =>
    v.electronicReportAndPaymentDue = Procedure.months ⟨x.caSaleMonth.year,x.caSaleMonth.month,1⟩ 2 ∧
    v.exciseCentsNumerator = 400*x.overProofWineGallons+200*x.atMostProofWineGallons+
      4*x.nonliquidAbove50WeightPercentOunces+2*x.nonliquidThrough50WeightPercentOunces ∧
    v.additionalLiquid32220CentsNumerator = 260*x.overProofWineGallons+130*x.atMostProofWineGallons ∧
    v.denominator = x.unitsPerGallonOrOunce

theorem carrier_agrees (x : CarrierMonth) (y : Outcome Manifest) :
    monthRun x = y ↔ monthLaw x y := by
  apply record_agrees
  · simp; grind
  · simp; grind
  · rintro ⟨d,t,s,n⟩; simp; grind

def carrier : Rule := rule monthLaw monthRun carrier_agrees ⟨⟨2025,11,30⟩,true,true,false,12,3,0,0,2⟩

structure Supplement where
  boardRequiresFiling : Bool
  reportRatherThanSchedule : Bool
  electronicallySubmitted : Bool
  filedByPrescribedTimeAndInPrescribedForm : Bool
  prescribedAuthentication : Bool
  failureOrRefusalToRender : Bool
  deriving Repr, ToJson, FromJson

structure Report where
  mayOrderAndPrescribeTimingContentAndVerification : Bool
  electronicFilingDue : Bool
  authenticateReport : Bool
  filingCompliant : Bool
  failureOrRefusalConstitutesMisdemeanor : Bool
  deriving Repr, DecidableEq, ToJson

def additionalRun (x : Supplement) : Outcome Report :=
  let report := x.boardRequiresFiling && x.reportRatherThanSchedule
  let ok := x.electronicallySubmitted && x.filedByPrescribedTimeAndInPrescribedForm &&
    (!report || x.prescribedAuthentication) && !x.failureOrRefusalToRender
  .ordinary ⟨true,x.boardRequiresFiling,report,!x.boardRequiresFiling || ok,report && x.failureOrRefusalToRender⟩

def additionalLaw (x : Supplement) : Outcome Report → Prop :=
  effectLaw True fun r => r.mayOrderAndPrescribeTimingContentAndVerification ∧
    r.electronicFilingDue = x.boardRequiresFiling ∧
    (r.authenticateReport ↔ x.reportRatherThanSchedule ∧ x.boardRequiresFiling) ∧
    (r.filingCompliant ↔ (x.boardRequiresFiling → ¬x.failureOrRefusalToRender ∧
      (r.authenticateReport → x.prescribedAuthentication) ∧ x.filedByPrescribedTimeAndInPrescribedForm ∧
      x.electronicallySubmitted)) ∧
    (r.failureOrRefusalConstitutesMisdemeanor ↔ x.failureOrRefusalToRender ∧ r.authenticateReport)

theorem supplement_agrees (x : Supplement) (y : Outcome Report) :
    additionalRun x = y ↔ additionalLaw x y := by
  cases y <;> simp [additionalRun,additionalLaw,effectLaw]
  rename_i a
  rcases a with ⟨p,e,a,c,m⟩
  rw [Report.mk.injEq,bool_equivalence _ a,bool_equivalence _ c,bool_equivalence _ m]
  simp; grind

def additional : Rule := rule additionalLaw additionalRun supplement_agrees ⟨true,true,true,true,false,false⟩

end TaxLaw.CheckCalifornia.Recent
