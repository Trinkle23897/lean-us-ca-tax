import TaxLaw.SupplementNotice
import TaxLaw.TaxProcedureDecisions
namespace TaxLaw.RealEstateLaw
open Lean
open TaxLaw.ReturnsAndCollectionLaw (resolve permits Resolution casesFor resolve_by_cases prescribed_effect)
open California (Date)
open California.Statute (plusDays)
open Supp (Notices Overpaid)
deriving instance Repr, ToJson, FromJson for Overpaid

inductive NoticePoint where
  | newValue (dateOfChange : Date) (writtenEmailRequest : Bool) (n : Notices)
  | validity (delivered assessmentValid taxesValid : Bool)
  | exemptions (closed processed : Bool)
  | extendTaxes (transmitted : Bool) (chargeOrCredit : Int)
  | negative (x : Overpaid)
  | collector (enrolled : Bool) (taxCents : Nat)
  | sendBill (adopted1605c : Bool)
  deriving Repr, ToJson, FromJson

inductive NoticeDuty where
  | wait
  | noticeAndAppealOutsideRegularPeriod (emailPermitted : Bool) (required : List String) (dates : Supp.Calendar)
  | validity (assessment taxes : Bool)
  | assessorToAuditor (required : List String)
  | enrollFieldsAndAmount (required : List String) (chargeOrCredit : Int)
  | payFromSupplementalReceipts (byDate : Date) (refundCents interestCents : Nat)
                               (accrual : Option (Date × Date))
  | sendToAndChargeCollector (taxCents : Nat)
  | mailOrTransmit (mandatoryDisclosures : List String)
  deriving Repr, ToJson, DecidableEq

def disclosures (adopted : Bool) :=
  Supp.assessmentData ++ ["amount due","date mailed","delinquency dates and penalties",
    "Article XIII A reappraisal","rates or amounts by revenue district and agency",
    "informal review","appeal forms: clerk address",
    if adopted then "appeal from mailing or transmission within 60 days"
    else "application and filing period for next year's reduction if informal review fails"]

def noticeRule : String → NoticePoint → Option (Resolution NoticeDuty)
  | "75.31", .newValue d email n => do
    guard (d.valid2025 && d.stamp ≤ n.assessmentNotice.printed.stamp)
    let dates ← (Supp.calendar n).toOption
    return .onlyWhen true .wait (.noticeAndAppealOutsideRegularPeriod email (Supp.required d.month) dates)
  | "75.32", .validity received a t =>
    some (.onlyWhen (!received) (.validity a t) (.validity a t))
  | "75.40", .exemptions closed processed =>
    some (.onlyWhen (closed && processed) .wait (.assessorToAuditor Supp.assessmentData))
  | "75.42", .extendTaxes ready amount =>
    some (.onlyWhen ready .wait (.enrollFieldsAndAmount Supp.assessmentData amount))
  | "75.43", .negative x => do
    guard (x.negativeEnrolled.valid2025 && x.sent.valid && x.negativeEnrolled.stamp≤x.sent.stamp)
    let (deadline,due,i) := Supp.repay x
    return ⟨due > 0,i > 0,.wait,.payFromSupplementalReceipts deadline due 0 none,
          .payFromSupplementalReceipts deadline due i (some (plusDays 30 x.negativeEnrolled,x.sent))⟩
  | "75.50", .collector entered amount =>
    some (.onlyWhen entered .wait (.sendToAndChargeCollector amount))
  | "75.51", .sendBill rule =>
    some ⟨true,rule,.wait,.mailOrTransmit (disclosures false),.mailOrTransmit (disclosures true)⟩
  | _,_ => none

theorem unchanged_even_if_not_received (a t : Bool) :
   resolve (noticeRule "75.32") (.validity false a t)=some (.validity a t) := rfl

theorem cap_by_payment (x : Overpaid) :
   (Supp.repay x).2.1 ≤ x.requestedPaidDueCents.2.1 - x.requestedPaidDueCents.2.2 := by
  exact Nat.min_le_right _ _

theorem thirty_days_then_ninety (x : Overpaid) :
    (Supp.repay x).2.2 > 0 ↔
      (Supp.repay x).2.1 > 0 ∧ x.section5096 ∧
      (plusDays 90 x.negativeEnrolled).stamp < x.sent.stamp ∧
      1000 ≤ x.interest5151CentsDay30ThroughMail := by
  unfold Supp.repay
  simp only [Bool.and_eq_true,decide_eq_true_eq]
  split <;> simp_all <;> omega

def countyClock (usesBill : Bool) : NoticePoint :=
  .newValue ⟨2025,4,29⟩ true {Supp.fall true with county1605cOrLA := usesBill}

def supplementCredit (days estimated : Nat) : NoticePoint :=
  let start := Date.mk 2025 4 1
  .negative ⟨start,plusDays days start,(280000,600000,420000),true,estimated⟩

set_option maxRecDepth 16000 in
theorem exact_ten_dollars :
    resolve (noticeRule "75.43") (supplementCredit 90 1000) =
      some (.payFromSupplementalReceipts ⟨2025,6,30⟩ 180000 0 none) ∧
    resolve (noticeRule "75.43") (supplementCredit 91 999) =
      some (.payFromSupplementalReceipts ⟨2025,6,30⟩ 180000 0 none) ∧
    resolve (noticeRule "75.43") (supplementCredit 91 1000) =
      some (.payFromSupplementalReceipts ⟨2025,6,30⟩ 180000 1000
                         (some (⟨2025,5,1⟩,⟨2025,7,1⟩))) := by decide +kernel

theorem statutory_notice (k : String) (x : NoticePoint) (v : NoticeDuty) :
    resolve (noticeRule k) x=some v ↔ permits (noticeRule k) x v :=
  prescribed_effect (noticeRule k) x v
end TaxLaw.RealEstateLaw
