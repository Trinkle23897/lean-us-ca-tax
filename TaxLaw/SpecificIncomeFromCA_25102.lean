import TaxLaw.SingleArticleOutcomes
import TaxLaw.ApportionFactors
import TaxLaw.ApportionIncome
import TaxLaw.CombinedReportAuthority
import TaxLaw.CombinedReporting
import TaxLaw.DwellingRelief
import TaxLaw.ExemptDealings
import TaxLaw.ExemptKinds
import TaxLaw.FundingAndThrift
import TaxLaw.ProhibitedPlan
import TaxLaw.PropertyAndPayInState
import TaxLaw.RetirementState
import TaxLaw.StateSourcesOfGroups
import TaxLaw.WaterScope

namespace TaxLaw.SingleDecisionsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)
open SectionRule (governed asserted)

inductive SpecificIncomeFromCA_25102Test where
  | byCA_25102 («facts» : TaxLaw.Multistate.Parties)
  | byCA_25103 («facts» : TaxLaw.Multistate.Parties)
  | byCA_25104 («facts» : TaxLaw.Multistate.Parties)
  | byCA_25116 («otherwiseApplies» : Bool × Option Nat × Nat)
  | byCA_25126 («facts» : TaxLaw.Multistate.Allocated)
  | byCA_25129 («facts» : TaxLaw.Multistate.Observed)
  | byCA_25130 («facts» : TaxLaw.Multistate.Valued)
  | byCA_25131 («facts» : TaxLaw.Multistate.Observed)
  | byCA_17510 («facts» : TaxLaw.Pension.Thrift)
  | byCA_218_5 («writtenAndConcurred» : Bool × Bool)
  | byCA_17631 («facts» : TaxLaw.TaxExempt.Transaction)
  | byCA_17632 («facts» : TaxLaw.TaxExempt.Transaction)
  | byCA_17636 («facts» : TaxLaw.TaxExempt.PlanKind)
  | byCA_17638 («facts» : TaxLaw.TaxExempt.Transaction)
  | byCA_23701b («facts» : TaxLaw.TaxExempt.Entity)
  | byCA_23701c («facts» : TaxLaw.TaxExempt.Entity)
  | byCA_23701e («facts» : TaxLaw.TaxExempt.Entity)
  | byCA_23701g («facts» : TaxLaw.TaxExempt.Entity)
  | byCA_23701i («facts» : TaxLaw.TaxExempt.Entity)
  | byCA_23701j («facts» : TaxLaw.TaxExempt.Entity)
  | byCA_23701k («facts» : TaxLaw.TaxExempt.Entity)
  | byCA_23701p («facts» : TaxLaw.TaxExempt.Entity)
  | byCA_23701w («facts» : TaxLaw.TaxExempt.Entity)
  | byCA_23701z («facts» : TaxLaw.TaxExempt.Entity)
  | byCA_23736_2 («facts» : TaxLaw.TaxExempt.Restricted)
  deriving Repr, ToJson, FromJson

inductive SpecificIncomeFromCA_25102Result where
  | instruction (value : SourceReading.Decision (String))
  | resultCA_25104 (value : SourceReading.Decision (String × Bool))
  | amountOrCount (value : SourceReading.Decision (Nat))
  | resultCA_25126 (value : SourceReading.Decision (Option Int))
  | resultCA_25129 (value : SourceReading.Decision (California.Enterprise.Factor))
  | resultCA_25131 (value : SourceReading.Decision (California.Enterprise.Factor × Nat))
  | resultCA_17510 (value : SourceReading.Decision ((Nat × Nat) × Nat))
  | test (value : SourceReading.Decision (Bool))
  | resultCA_17638 (value : SourceReading.Decision (Option Nat))
  | resultCA_23701b (value : SourceReading.Decision (String × Bool × String))
  deriving Repr, ToJson, DecidableEq

def specificIncomeFromCA_25102Plan : SpecificIncomeFromCA_25102Test → Plan SpecificIncomeFromCA_25102Result
  | .byCA_25102 x =>
    ⟨"25102",[singleArticle Multistate.relatedControl.rule .instruction
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_25103 x =>
    ⟨"25103",[singleArticle Multistate.underpricing.rule .instruction
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_25104 x =>
    ⟨"25104",[singleArticle Multistate.commonCorporations.rule .resultCA_25104
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_25116 x =>
    ⟨"25116",[singleArticle Multistate.edgeVersion.rule .amountOrCount
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_25126 x =>
    ⟨"25126",[singleArticle Multistate.dividendPart.rule .resultCA_25126
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_25129 x =>
    ⟨"25129",[singleArticle Multistate.propertyFactor.rule .resultCA_25129
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_25130 x =>
    ⟨"25130",[singleArticle Multistate.ownershipOrRent.rule .amountOrCount
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_25131 x =>
    ⟨"25131",[singleArticle Multistate.propertyMean.rule .resultCA_25131
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_17510 x =>
    ⟨"17510",[singleArticle Pension.thrift.rule .resultCA_17510
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_218_5 x =>
    ⟨"218.5",[singleArticle Relief.identify.rule .instruction
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_17631 x =>
    ⟨"17631",[singleArticle TaxExempt.qualifies.rule .test
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_17632 x =>
    ⟨"17632",[singleArticle TaxExempt.unrelatedPlan.rule .instruction
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_17636 x =>
    ⟨"17636",[singleArticle TaxExempt.caScope.rule .test
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_17638 x =>
    ⟨"17638",[singleArticle TaxExempt.reinstatement.rule .resultCA_17638
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_23701b x =>
    ⟨"23701b",[singleArticle TaxExempt.beneficialOrder.rule .resultCA_23701b
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_23701c x =>
    ⟨"23701c",[singleArticle TaxExempt.burial.rule .resultCA_23701b
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_23701e x =>
    ⟨"23701e",[singleArticle TaxExempt.businessLeague.rule .resultCA_23701b
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_23701g x =>
    ⟨"23701g",[singleArticle TaxExempt.clubs.rule .resultCA_23701b
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_23701i x =>
    ⟨"23701i",[singleArticle TaxExempt.employeeSafety.rule .resultCA_23701b
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_23701j x =>
    ⟨"23701j",[singleArticle TaxExempt.localPension.rule .resultCA_23701b
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_23701k x =>
    ⟨"23701k",[singleArticle TaxExempt.treasury.rule .resultCA_23701b
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_23701p x =>
    ⟨"23701p",[singleArticle TaxExempt.keogh.rule .resultCA_23701b
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_23701w x =>
    ⟨"23701w",[singleArticle TaxExempt.veteran.rule .resultCA_23701b
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_23701z x =>
    ⟨"23701z",[singleArticle TaxExempt.safeguards.rule .resultCA_23701b
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_23736_2 x =>
    ⟨"23736.2",[singleArticle TaxExempt.historicalLimits.rule .test
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩

def specificIncomeFromCA_25102Rule := readPlan specificIncomeFromCA_25102Plan
theorem specificIncomeFromCA_25102_cases (k : String) (x : SpecificIncomeFromCA_25102Test) (v : Judgments SpecificIncomeFromCA_25102Result) :
    resolve (specificIncomeFromCA_25102Rule k) x = some v ↔ permits (specificIncomeFromCA_25102Rule k) x v :=
  prescribed_effect _ _ _
end TaxLaw.SingleDecisionsLaw
