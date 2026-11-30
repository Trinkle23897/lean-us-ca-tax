import TaxLaw.StatuteFormats
import TaxLaw.CreditOrder
import TaxLaw.EffectiveDayAndYear
import TaxLaw.IndividualRules
import TaxLaw.OpenAndClosedDefinitions
import TaxLaw.PartBasis
import TaxLaw.PartContinuity
import TaxLaw.PartEntities
import TaxLaw.PartMeaning
import TaxLaw.PartYear
import TaxLaw.PartsAndChapters
import TaxLaw.StateChoice
import TaxLaw.TiesToEarlierLaw

namespace TaxLaw.SectionDecisionsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)
open SectionRule (governed asserted)

inductive EnactConformInput where
  | readCA_17001 («input» : Nat)
  | readCA_17003 («input» : String)
  | readCA_17004 («input» : TaxLaw.Conform.Person × Bool)
  | readCA_17006 («input» : TaxLaw.Conform.Capacity × Bool)
  | readCA_17012 («input» : TaxLaw.Conform.Recognition × Option TaxLaw.Date × Option TaxLaw.Date × Option TaxLaw.Date)
  | readCA_17020_11 («input» : TaxLaw.Conform.Motor)
  | readCA_17020_1 («input» : TaxLaw.Conform.BasisFacts)
  | readCA_17020_2 («input» : TaxLaw.Conform.BasisFacts)
  | readCA_17020_3 («input» : TaxLaw.Conform.BasisFacts)
  | readCA_17020_4 («input» : TaxLaw.Conform.BasisFacts)
  | readCA_17020_9 («input» : TaxLaw.Conform.Savings)
  | readCA_17020 («publicFunctions» : Bool)
  | readCA_17021 («input» : Bool × Bool)
  | readCA_17022 («input» : Bool × Bool × Bool)
  | readCA_17023 («input» : Bool × Bool × Bool × Bool)
  | readCA_17024 («input» : California.Date)
  | readCA_17029 («input» : TaxLaw.Conform.PriorItem × TaxLaw.Date × TaxLaw.Date)
  | readCA_17032 («input» : String × String)
  | readCA_17035 («required18662» : Bool)
  | readCA_17036 («input» : Bool × Bool × Bool)
  | readCA_17039_1 («input» : Bool × Nat × Nat × Nat)
  | readCA_23001 («input» : Nat)
  | readCA_23002 («input» : TaxLaw.Conform.TaxPart × Bool)
  | readCA_23004 («input» : Bool × String)
  | readCA_23033 («input» : TaxLaw.Conform.Recognition × Option TaxLaw.Date × Option TaxLaw.Date × Option TaxLaw.Date)
  | readCA_23035 («input» : Bool × Bool × Bool × Bool)
  | readCA_23036_1 («input» : Bool × Nat × Nat × Nat)
  | readCA_23037 («input» : TaxLaw.Conform.TaxPart × Bool)
  deriving Repr, ToJson, FromJson

inductive EnactConformValue where
  | instruction (value : SourceReading.Decision (String))
  | outCA_17003 (value : SourceReading.Decision (Option String))
  | outCA_17012 (value : SourceReading.Decision (Option TaxLaw.Date))
  | outCA_17020_11 (value : SourceReading.Decision (Bool × String))
  | test (value : SourceReading.Decision (Bool))
  | outCA_17024 (value : SourceReading.Decision (Nat × Nat × Nat × Bool))
  | outCA_17029 (value : SourceReading.Decision (TaxLaw.Conform.PriorItem × String))
  | amountOrCount (value : SourceReading.Decision (Nat))
  | outCA_23004 (value : SourceReading.Decision (String × String))
  deriving Repr, ToJson, DecidableEq

def enactConformPlan : EnactConformInput → Plan EnactConformValue
  | .readCA_17001 x =>
    ⟨"17001",[SingleDecisionsLaw.singleArticle Conform.personalTitle.rule .instruction
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_17003 x =>
    ⟨"17003",[SingleDecisionsLaw.singleArticle Conform.personalBoard.rule .outCA_17003
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_17004 x =>
    ⟨"17004",[SingleDecisionsLaw.singleArticle Conform.taxpayer.rule .instruction
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_17006 x =>
    ⟨"17006",[SingleDecisionsLaw.singleArticle Conform.fiduciary.rule .instruction
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_17012 x =>
    ⟨"17012",[SingleDecisionsLaw.singleArticle Conform.paidOrIncurred.rule .outCA_17012
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_17020_11 x =>
    ⟨"17020.11",[SingleDecisionsLaw.singleArticle Conform.operatingAgreement.rule .outCA_17020_11
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_17020_1 x =>
    ⟨"17020.1",[SingleDecisionsLaw.singleArticle Conform.substituted.rule .test
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_17020_2 x =>
    ⟨"17020.2",[SingleDecisionsLaw.singleArticle Conform.transferred.rule .test
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_17020_3 x =>
    ⟨"17020.3",[SingleDecisionsLaw.singleArticle Conform.exchanged.rule .test
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_17020_4 x =>
    ⟨"17020.4",[SingleDecisionsLaw.singleArticle Conform.noRecognition.rule .test
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_17020_9 x =>
    ⟨"17020.9",[SingleDecisionsLaw.singleArticle Conform.mortgageLender.rule .test
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_17020 x =>
    ⟨"17020",[SingleDecisionsLaw.singleArticle Conform.trade.rule .instruction
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_17021 x =>
    ⟨"17021",[SingleDecisionsLaw.singleArticle Conform.formerSpouse.rule .instruction
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_17022 x =>
    ⟨"17022",[SingleDecisionsLaw.singleArticle Conform.military.rule .instruction
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_17023 x =>
    ⟨"17023",[SingleDecisionsLaw.singleArticle Conform.attorneyOfFTB.rule .instruction
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_17024 x =>
    ⟨"17024",[SingleDecisionsLaw.singleArticle Conform.previousCode.rule .outCA_17024
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_17029 x =>
    ⟨"17029",[SingleDecisionsLaw.singleArticle Conform.repealPersonal.rule .outCA_17029
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_17032 x =>
    ⟨"17032",[SingleDecisionsLaw.singleArticle Conform.personalHeading.rule .instruction
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_17035 x =>
    ⟨"17035",[SingleDecisionsLaw.singleArticle Conform.withholdingAgent.rule .instruction
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_17036 x =>
    ⟨"17036",[SingleDecisionsLaw.singleArticle Conform.notice.rule .instruction
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_17039_1 x =>
    ⟨"17039.1",[SingleDecisionsLaw.singleArticle Conform.naturalPIT.rule .amountOrCount
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_23001 x =>
    ⟨"23001",[SingleDecisionsLaw.singleArticle Conform.companyTitle.rule .instruction
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_23002 x =>
    ⟨"23002",[SingleDecisionsLaw.singleArticle Conform.applyingPart11.rule .instruction
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_23004 x =>
    ⟨"23004",[SingleDecisionsLaw.singleArticle Conform.ftbAuthorization.rule .outCA_23004
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_23033 x =>
    ⟨"23033",[SingleDecisionsLaw.singleArticle Conform.corporationPaid.rule .outCA_17012
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_23035 x =>
    ⟨"23035",[SingleDecisionsLaw.singleArticle Conform.companyCounsel.rule .instruction
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_23036_1 x =>
    ⟨"23036.1",[SingleDecisionsLaw.singleArticle Conform.naturalCompany.rule .amountOrCount
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_23037 x =>
    ⟨"23037",[SingleDecisionsLaw.singleArticle Conform.companyTaxpayer.rule .instruction
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩

def enactConformRule := readPlan enactConformPlan
theorem enactConform_cases (k : String) (x : EnactConformInput) (v : Judgments EnactConformValue) :
    resolve (enactConformRule k) x = some v ↔ permits (enactConformRule k) x v :=
  prescribed_effect _ _ _
end TaxLaw.SectionDecisionsLaw
