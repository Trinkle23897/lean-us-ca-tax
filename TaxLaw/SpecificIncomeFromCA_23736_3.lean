import TaxLaw.SingleArticleOutcomes
import TaxLaw.ContactAssessment
import TaxLaw.DisasterCountyAssistance
import TaxLaw.ExecutorExposure
import TaxLaw.ExemptDealings
import TaxLaw.GrantRecovery
import TaxLaw.HistoricalGrants
import TaxLaw.IndividualRules
import TaxLaw.PastCounty
import TaxLaw.UnrelatedIncome

namespace TaxLaw.SingleDecisionsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)
open SectionRule (governed asserted)

inductive SpecificIncomeFromCA_23736_3Test where
  | byCA_23736_3 («facts» : TaxLaw.TaxExempt.Restricted)
  | byCA_23736_4 («facts» : TaxLaw.TaxExempt.Restricted)
  | byCA_23741 («facts» : TaxLaw.TaxExempt.Rent)
  | byCA_19512 («facts» : TaxLaw.TaxableYear.Fiduciary)
  | byCA_19516 («facts» : TaxLaw.TaxableYear.Fiduciary)
  | byCA_19778 («facts» : TaxLaw.TaxableYear.Correction)
  | byCA_182 («facts» : TaxLaw.Weather.Delinquencies)
  | byCA_183 («facts» : TaxLaw.Weather.Delinquencies)
  | byCA_195_102 («facts» : TaxLaw.Weather.Reconcile)
  | byCA_195_105 («facts» : TaxLaw.Weather.Reconcile)
  | byCA_195_108 («facts» : TaxLaw.Weather.Reconcile)
  | byCA_195_111 («facts» : TaxLaw.Weather.Reconcile)
  | byCA_195_117 («facts» : TaxLaw.Weather.Reconcile)
  | byCA_195_121 («facts» : TaxLaw.Weather.Reconcile)
  | byCA_195_124 («facts» : TaxLaw.Weather.Reconcile)
  | byCA_195_129 («facts» : TaxLaw.Weather.Reconcile)
  | byCA_195_132 («facts» : TaxLaw.Weather.Reconcile)
  | byCA_195_135 («facts» : TaxLaw.Weather.Reconcile)
  | byCA_195_138 («facts» : TaxLaw.Weather.Reconcile)
  | byCA_195_141 («facts» : TaxLaw.Weather.Reconcile)
  | byCA_195_144 («facts» : TaxLaw.Weather.Reconcile)
  | byCA_195_165 («facts» : TaxLaw.Weather.Reconcile)
  | byCA_195_168 («facts» : TaxLaw.Weather.Reconcile)
  | byCA_195_171 («facts» : TaxLaw.Weather.Reconcile)
  | byCA_195_177 («facts» : TaxLaw.Weather.Reconcile)
  deriving Repr, ToJson, FromJson

inductive SpecificIncomeFromCA_23736_3Result where
  | resultCA_23736_3 (value : SourceReading.Decision (Option Nat))
  | amountOrCount (value : SourceReading.Decision (Nat))
  | resultCA_19512 (value : SourceReading.Decision (Bool × Bool))
  | resultCA_182 (value : SourceReading.Decision (Nat × Nat × Nat × Nat × Nat))
  | resultCA_183 (value : SourceReading.Decision (Nat × Nat × String))
  | resultCA_195_102 (value : SourceReading.Decision (Option TaxLaw.Date × Option TaxLaw.Date × Nat))
  deriving Repr, ToJson, DecidableEq

def specificIncomeFromCA_23736_3Plan : SpecificIncomeFromCA_23736_3Test → Plan SpecificIncomeFromCA_23736_3Result
  | .byCA_23736_3 x =>
    ⟨"23736.3",[singleArticle TaxExempt.noticeRule.rule .resultCA_23736_3
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_23736_4 x =>
    ⟨"23736.4",[singleArticle TaxExempt.futureYear.rule .resultCA_23736_3
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_23741 x =>
    ⟨"23741",[singleArticle TaxExempt.churchRental.rule .amountOrCount
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_19512 x =>
    ⟨"19512",[singleArticle TaxableYear.acting.rule .resultCA_19512
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_19516 x =>
    ⟨"19516",[singleArticle TaxableYear.personalPayment.rule .amountOrCount
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_19778 x =>
    ⟨"19778",[singleArticle TaxableYear.distinctRate.rule .resultCA_23736_3
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_182 x =>
    ⟨"182",[singleArticle Weather.certifyStorm.rule .resultCA_182
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_183 x =>
    ⟨"183",[singleArticle Weather.allocated86.rule .resultCA_183
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_195_102 x =>
    ⟨"195.102",[singleArticle Weather.record195_102.rule .resultCA_195_102
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_195_105 x =>
    ⟨"195.105",[singleArticle Weather.record195_105.rule .resultCA_195_102
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_195_108 x =>
    ⟨"195.108",[singleArticle Weather.record195_108.rule .resultCA_195_102
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_195_111 x =>
    ⟨"195.111",[singleArticle Weather.record195_111.rule .resultCA_195_102
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_195_117 x =>
    ⟨"195.117",[singleArticle Weather.record195_117.rule .resultCA_195_102
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_195_121 x =>
    ⟨"195.121",[singleArticle Weather.record195_121.rule .resultCA_195_102
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_195_124 x =>
    ⟨"195.124",[singleArticle Weather.record195_124.rule .resultCA_195_102
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_195_129 x =>
    ⟨"195.129",[singleArticle Weather.record195_129.rule .resultCA_195_102
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_195_132 x =>
    ⟨"195.132",[singleArticle Weather.record195_132.rule .resultCA_195_102
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_195_135 x =>
    ⟨"195.135",[singleArticle Weather.record195_135.rule .resultCA_195_102
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_195_138 x =>
    ⟨"195.138",[singleArticle Weather.record195_138.rule .resultCA_195_102
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_195_141 x =>
    ⟨"195.141",[singleArticle Weather.record195_141.rule .resultCA_195_102
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_195_144 x =>
    ⟨"195.144",[singleArticle Weather.record195_144.rule .resultCA_195_102
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_195_165 x =>
    ⟨"195.165",[singleArticle Weather.record195_165.rule .resultCA_195_102
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_195_168 x =>
    ⟨"195.168",[singleArticle Weather.record195_168.rule .resultCA_195_102
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_195_171 x =>
    ⟨"195.171",[singleArticle Weather.record195_171.rule .resultCA_195_102
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_195_177 x =>
    ⟨"195.177",[singleArticle Weather.record195_177.rule .resultCA_195_102
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩

def specificIncomeFromCA_23736_3Rule := readPlan specificIncomeFromCA_23736_3Plan
theorem specificIncomeFromCA_23736_3_cases (k : String) (x : SpecificIncomeFromCA_23736_3Test) (v : Judgments SpecificIncomeFromCA_23736_3Result) :
    resolve (specificIncomeFromCA_23736_3Rule k) x = some v ↔ permits (specificIncomeFromCA_23736_3Rule k) x v :=
  prescribed_effect _ _ _
end TaxLaw.SingleDecisionsLaw
