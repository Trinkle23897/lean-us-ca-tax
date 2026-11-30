import TaxLaw.StatuteFormats
import TaxLaw.DieselVendor
import TaxLaw.IndividualRules
import TaxLaw.RefundHearing
import TaxLaw.SpecialDeadlines

namespace TaxLaw.SectionDecisionsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)
open SectionRule (governed asserted)

inductive EnactExciseReimbursementInput where
  | readCA_11576 («input» : TaxLaw.Procedure.JudgmentInterest)
  | readCA_30364 («input» : Bool)
  | readCA_30404 («input» : TaxLaw.Procedure.Recourse)
  | readCA_30405 («input» : Bool)
  | readCA_30406 («input» : TaxLaw.Procedure.Judgment)
  | readCA_32403 («input» : Bool)
  | readCA_50141 («input» : Bool)
  | readCA_50146 («input» : TaxLaw.Procedure.Recourse)
  | readCA_50147 («input» : Bool)
  | readCA_50148 («input» : TaxLaw.Procedure.Judgment)
  | readCA_60506 («demand» : Bool) («ignored» : Bool) («unusedField3» : TaxLaw.Date)
  | readCA_60545 («input» : Bool)
  | readCA_8149_5 («input» : Bool)
  | readCA_8149 («input» : TaxLaw.Procedure.Recourse)
  deriving Repr, ToJson, FromJson

inductive EnactExciseReimbursementValue where
  | outCA_11576 (value : SourceReading.Decision (Option (Nat × Nat × Nat × String)))
  | test (value : SourceReading.Decision (Bool))
  | outCA_30406 (value : SourceReading.Decision (Nat × Nat))
  | outCA_60506 (value : SourceReading.Decision (Bool × Option TaxLaw.Date))
  deriving Repr, ToJson, DecidableEq

def enactExciseReimbursementPlan : EnactExciseReimbursementInput → Plan EnactExciseReimbursementValue
  | .readCA_11576 x =>
    ⟨"11576",[SingleDecisionsLaw.singleArticle ExciseReimbursement.interestJudgment_11576.rule .outCA_11576
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_30364 x =>
    ⟨"30364",[SingleDecisionsLaw.singleArticle ExciseReimbursement.waived_30364.rule .test
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_30404 x =>
    ⟨"30404",[SingleDecisionsLaw.singleArticle ExciseReimbursement.noResponse_30404.rule .test
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_30405 x =>
    ⟨"30405",[SingleDecisionsLaw.singleArticle ExciseReimbursement.noSuit_30405.rule .test
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_30406 x =>
    ⟨"30406",[SingleDecisionsLaw.singleArticle ExciseReimbursement.balance_30406.rule .outCA_30406
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_32403 x =>
    ⟨"32403",[SingleDecisionsLaw.singleArticle ExciseReimbursement.waived_32403.rule .test
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_50141 x =>
    ⟨"50141",[SingleDecisionsLaw.singleArticle ExciseReimbursement.waived_50141.rule .test
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_50146 x =>
    ⟨"50146",[SingleDecisionsLaw.singleArticle ExciseReimbursement.noResponse_50146.rule .test
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_50147 x =>
    ⟨"50147",[SingleDecisionsLaw.singleArticle ExciseReimbursement.noSuit_50147.rule .test
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_50148 x =>
    ⟨"50148",[SingleDecisionsLaw.singleArticle ExciseReimbursement.balance_50148.rule .outCA_30406
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_60506 x1 x2 x3 =>
    ⟨"60506",[SingleDecisionsLaw.singleArticle ExciseReimbursement.inspect_60506.rule .outCA_60506
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) (x1,x2,x3))]⟩
  | .readCA_60545 x =>
    ⟨"60545",[SingleDecisionsLaw.singleArticle ExciseReimbursement.noSuit_60545.rule .test
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_8149_5 x =>
    ⟨"8149.5",[SingleDecisionsLaw.singleArticle ExciseReimbursement.noSuit_8149_5.rule .test
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_8149 x =>
    ⟨"8149",[SingleDecisionsLaw.singleArticle ExciseReimbursement.noResponse_8149.rule .test
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩

def enactExciseReimbursementRule := readPlan enactExciseReimbursementPlan
theorem enactExciseReimbursement_cases (k : String) (x : EnactExciseReimbursementInput) (v : Judgments EnactExciseReimbursementValue) :
    resolve (enactExciseReimbursementRule k) x = some v ↔ permits (enactExciseReimbursementRule k) x v :=
  prescribed_effect _ _ _
end TaxLaw.SectionDecisionsLaw
