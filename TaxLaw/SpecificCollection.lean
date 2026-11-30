import TaxLaw.SingleArticleOutcomes
import TaxLaw.PurchaserExposure
import TaxLaw.RefundHearing
import TaxLaw.ReturnExcess
import TaxLaw.SuccessorSale

namespace TaxLaw.SingleDecisionsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)
open SectionRule (governed asserted)

inductive SpecificCollectionTest where
  | byCA_60546 («facts» : TaxLaw.ExciseReimbursement.FuelAward)
  | byCA_8127 («facts» : TaxLaw.ExciseReimbursement.Reimburse)
  | byCA_8150 («facts» : TaxLaw.ExciseReimbursement.FuelAward)
  | byCA_9174 («facts» : TaxLaw.ExciseReimbursement.FuelAward)
  | byCA_11522 («facts» : TaxLaw.Merchants.Succession)
  | byCA_38562 («facts» : TaxLaw.Merchants.Succession)
  deriving Repr, ToJson, FromJson

inductive SpecificCollectionResult where
  | resultCA_60546 (value : SourceReading.Decision (TaxLaw.ExciseReimbursement.SettlementAmount))
  | resultCA_8127 (value : SourceReading.Decision (TaxLaw.ExciseReimbursement.Allocated))
  | resultCA_11522 (value : SourceReading.Decision (TaxLaw.Merchants.Clearance))
  deriving Repr, ToJson, DecidableEq

def specificCollectionPlan : SpecificCollectionTest → Plan SpecificCollectionResult
  | .byCA_60546 x =>
    ⟨"60546",[singleArticle ExciseReimbursement.balance_60546.rule .resultCA_60546
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_8127 x =>
    ⟨"8127",[singleArticle ExciseReimbursement.controller_8127.rule .resultCA_8127
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_8150 x =>
    ⟨"8150",[singleArticle ExciseReimbursement.balance_8150.rule .resultCA_60546
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_9174 x =>
    ⟨"9174",[singleArticle ExciseReimbursement.balance_9174.rule .resultCA_60546
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_11522 x =>
    ⟨"11522",[singleArticle ExciseSecurity.buyer_11522.rule .resultCA_11522
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_38562 x =>
    ⟨"38562",[singleArticle ExciseSecurity.buyer_38562.rule .resultCA_11522
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩

def specificCollectionRule := readPlan specificCollectionPlan
theorem specificCollection_cases (k : String) (x : SpecificCollectionTest) (v : Judgments SpecificCollectionResult) :
    resolve (specificCollectionRule k) x = some v ↔ permits (specificCollectionRule k) x v :=
  prescribed_effect _ _ _
end TaxLaw.SingleDecisionsLaw
