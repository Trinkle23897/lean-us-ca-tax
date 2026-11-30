import TaxLaw.StatuteFormats
import TaxLaw.CollectionAlternate
import TaxLaw.CollectorBooks
import TaxLaw.IndividualRules
import TaxLaw.ParcelPartition
import TaxLaw.PaymentForms
import TaxLaw.ReplicatedTax

namespace TaxLaw.SectionDecisionsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)
open SectionRule (governed asserted)

inductive EnactBillPaymentInput where
  | readCA_2501 («t» : TaxLaw.BillPayment.Tender) («chapterAuthorized» : Bool)
  | readCA_2506 («s» : TaxLaw.BillPayment.Clearance) («accepted» : TaxLaw.Date)
  | readCA_2509_1 («s» : TaxLaw.BillPayment.Clearance) («accepted» : TaxLaw.Date) («dulyAuthorized» : Nat) («actual» : Nat)
  | readCA_2631 («input» : Nat)
  | readCA_2781 («input» : TaxLaw.BillPayment.Replicate)
  | readCA_2782 («input» : TaxLaw.BillPayment.Replicate)
  | readCA_2827 («input» : TaxLaw.BillPayment.Partition)
  | readCA_2859 («input» : Nat)
  deriving Repr, ToJson, FromJson

inductive EnactBillPaymentValue where
  | test (value : SourceReading.Decision (Bool))
  | outCA_2506 (value : SourceReading.Decision (Option TaxLaw.Date))
  | amountOrCount (value : SourceReading.Decision (Nat))
  | outCA_2631 (value : SourceReading.Decision (Int × Int))
  | outCA_2781 (value : SourceReading.Decision (Except String TaxLaw.BillPayment.ReturnItem))
  | outCA_2782 (value : SourceReading.Decision (Except String Nat))
  deriving Repr, ToJson, DecidableEq

def enactBillPaymentPlan : EnactBillPaymentInput → Plan EnactBillPaymentValue
  | .readCA_2501 x1 x2 =>
    ⟨"2501",[SingleDecisionsLaw.singleArticle BillPayment.soleMedia.rule .test
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) (x1,x2))]⟩
  | .readCA_2506 x1 x2 =>
    ⟨"2506",[SingleDecisionsLaw.singleArticle BillPayment.paperCredit.rule .outCA_2506
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) (x1,x2))]⟩
  | .readCA_2509_1 x1 x2 x3 x4 =>
    ⟨"2509.1",[SingleDecisionsLaw.singleArticle BillPayment.returnedFee.rule .amountOrCount
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) (x1,x2,x3,x4))]⟩
  | .readCA_2631 x =>
    ⟨"2631",[SingleDecisionsLaw.singleArticle BillPayment.handover.rule .outCA_2631
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_2781 x =>
    ⟨"2781",[SingleDecisionsLaw.singleArticle BillPayment.replicatedReturn.rule .outCA_2781
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_2782 x =>
    ⟨"2782",[SingleDecisionsLaw.singleArticle BillPayment.interest.rule .outCA_2782
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_2827 x =>
    ⟨"2827",[SingleDecisionsLaw.singleArticle BillPayment.rest.rule .outCA_2782
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_2859 x =>
    ⟨"2859",[SingleDecisionsLaw.singleArticle BillPayment.successor.rule .outCA_2631
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩

def enactBillPaymentRule := readPlan enactBillPaymentPlan
theorem enactBillPayment_cases (k : String) (x : EnactBillPaymentInput) (v : Judgments EnactBillPaymentValue) :
    resolve (enactBillPaymentRule k) x = some v ↔ permits (enactBillPaymentRule k) x v :=
  prescribed_effect _ _ _
end TaxLaw.SectionDecisionsLaw
