import TaxLaw.SingleArticleOutcomes
import TaxLaw.AbstractEntries
import TaxLaw.PaymentForms
import TaxLaw.SmallBalances
import TaxLaw.UnsecuredRemedies

namespace TaxLaw.SingleDecisionsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)
open SectionRule (governed asserted)

inductive SpecificPropertyCollectionTest where
  | byCA_2504 («facts» : TaxLaw.BillPayment.Tender)
  | byCA_2611_4 («facts» : TaxLaw.BillPayment.Difference)
  | byCA_2635_5 («facts» : TaxLaw.BillPayment.Difference)
  | byCA_2635 («facts» : TaxLaw.BillPayment.Difference)
  | byCA_2927 («items» : List (Nat × Nat))
  | byCA_2955 («facts» : TaxLaw.UnsecuredBooks.Objection)
  deriving Repr, ToJson, FromJson

inductive SpecificPropertyCollectionResult where
  | test (value : SourceReading.Decision (Bool))
  | resultCA_2611_4 (value : SourceReading.Decision (Bool × Nat))
  | amountOrCount (value : SourceReading.Decision (Nat))
  | resultCA_2927 (value : SourceReading.Decision (List (Nat × Nat)))
  | resultCA_2955 (value : SourceReading.Decision (Nat × Nat))
  deriving Repr, ToJson, DecidableEq

def specificPropertyCollectionPlan : SpecificPropertyCollectionTest → Plan SpecificPropertyCollectionResult
  | .byCA_2504 x =>
    ⟨"2504",[singleArticle BillPayment.negotiable.rule .test
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_2611_4 x =>
    ⟨"2611.4",[singleArticle BillPayment.deferOnly.rule .resultCA_2611_4
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_2635_5 x =>
    ⟨"2635.5",[singleArticle BillPayment.applyDelinquency.rule .amountOrCount
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_2635 x =>
    ⟨"2635",[singleArticle BillPayment.notify.rule .test
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_2927 x =>
    ⟨"2927",[singleArticle UnsecuredBooks.unpaidList.rule .resultCA_2927
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_2955 x =>
    ⟨"2955",[singleArticle UnsecuredBooks.costs.rule .resultCA_2955
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩

def specificPropertyCollectionRule := readPlan specificPropertyCollectionPlan
theorem specificPropertyCollection_cases (k : String) (x : SpecificPropertyCollectionTest) (v : Judgments SpecificPropertyCollectionResult) :
    resolve (specificPropertyCollectionRule k) x = some v ↔ permits (specificPropertyCollectionRule k) x v :=
  prescribed_effect _ _ _
end TaxLaw.SingleDecisionsLaw
