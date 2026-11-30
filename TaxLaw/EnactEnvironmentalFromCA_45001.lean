import TaxLaw.StatuteResult
import TaxLaw.LaterOperators
import TaxLaw.RegulatoryFunds

namespace TaxLaw.SectionDecisionsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)
open SectionRule (governed asserted)

inductive EnactEnvironmentalFromCA_45001Input where
  | readCA_45001 («inScope» : Bool)
  | readCA_45003 («input» : Bool)
  | readCA_45005 («input» : Bool × Bool)
  | readCA_45006 («input» : Bool × Bool × Bool × Bool)
  | readCA_45007 («input» : Bool)
  | readCA_45009 («liablePRC48000» : Bool)
  | readCA_45852 («input» : Bool × Bool)
  | readCA_45855 («hasSolidWasteInformation» : Bool)
  | readCA_45952 («input» : Bool × Bool × Bool × Bool)
  | readCA_45983 («input» : Bool × Bool × Bool)
  | readCA_45984 («inScope» : Bool)
  | readCA_53000 («inScope» : Bool)
  | readCA_53003 («inScope» : Bool)
  | readCA_53007 («operatorSubjectToPart» : Bool)
  | readCA_55001 («inScope» : Bool)
  | readCA_55003 («input» : Bool)
  | readCA_55004 («owesCoveredFee» : Bool)
  | readCA_55021 («input» : Bool)
  | readCA_55302 («input» : Bool × Bool)
  | readCA_55362 («input» : Bool × Bool × Bool × Bool)
  deriving Repr, ToJson, FromJson

inductive EnactEnvironmentalFromCA_45001Value where
  | instruction (value : SourceReading.Decision (String))
  | test (value : SourceReading.Decision (Bool))
  | outCA_45005 (value : SourceReading.Decision (Bool × Bool))
  | outCA_45952 (value : SourceReading.Decision (Option (Nat × Nat × Nat × Nat)))
  deriving Repr, ToJson, DecidableEq

def enactEnvironmentalFromCA_45001Plan : EnactEnvironmentalFromCA_45001Input → Plan EnactEnvironmentalFromCA_45001Value
  | .readCA_45001 x =>
    ⟨"45001",[SingleDecisionsLaw.singleArticle Environmental.title_45001.rule .instruction
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_45003 x =>
    ⟨"45003",[SingleDecisionsLaw.singleArticle Environmental.interpret_45003.rule .test
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_45005 x =>
    ⟨"45005",[SingleDecisionsLaw.singleArticle Environmental.prior_45005.rule .outCA_45005
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_45006 x =>
    ⟨"45006",[SingleDecisionsLaw.singleArticle Environmental.participants_45006.rule .test
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_45007 x =>
    ⟨"45007",[SingleDecisionsLaw.singleArticle Environmental.authority_45007.rule .instruction
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_45009 x =>
    ⟨"45009",[SingleDecisionsLaw.singleArticle Environmental.payer_45009.rule .test
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_45852 x =>
    ⟨"45852",[SingleDecisionsLaw.singleArticle Environmental.examine_45852.rule .test
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_45855 x =>
    ⟨"45855",[SingleDecisionsLaw.singleArticle Environmental.department_45855.rule .test
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_45952 x =>
    ⟨"45952",[SingleDecisionsLaw.singleArticle Environmental.records_45952.rule .outCA_45952
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_45983 x =>
    ⟨"45983",[SingleDecisionsLaw.singleArticle Environmental.successor_45983.rule .test
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_45984 x =>
    ⟨"45984",[SingleDecisionsLaw.singleArticle Environmental.access_45984.rule .instruction
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_53000 x =>
    ⟨"53000",[SingleDecisionsLaw.singleArticle Environmental.name_53000.rule .instruction
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_53003 x =>
    ⟨"53003",[SingleDecisionsLaw.singleArticle Environmental.procedure_53003.rule .instruction
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_53007 x =>
    ⟨"53007",[SingleDecisionsLaw.singleArticle Environmental.enroll_53007.rule .test
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_55001 x =>
    ⟨"55001",[SingleDecisionsLaw.singleArticle Environmental.name_55001.rule .instruction
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_55003 x =>
    ⟨"55003",[SingleDecisionsLaw.singleArticle Environmental.department_55003.rule .instruction
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_55004 x =>
    ⟨"55004",[SingleDecisionsLaw.singleArticle Environmental.liable_55004.rule .test
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_55021 x =>
    ⟨"55021",[SingleDecisionsLaw.singleArticle Environmental.liable_55021.rule .test
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_55302 x =>
    ⟨"55302",[SingleDecisionsLaw.singleArticle Environmental.examine_55302.rule .test
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_55362 x =>
    ⟨"55362",[SingleDecisionsLaw.singleArticle Environmental.records_55362.rule .outCA_45952
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩

def enactEnvironmentalFromCA_45001Rule := readPlan enactEnvironmentalFromCA_45001Plan
theorem enactEnvironmentalFromCA_45001_cases (k : String) (x : EnactEnvironmentalFromCA_45001Input) (v : Judgments EnactEnvironmentalFromCA_45001Value) :
    resolve (enactEnvironmentalFromCA_45001Rule k) x = some v ↔ permits (enactEnvironmentalFromCA_45001Rule k) x v :=
  prescribed_effect _ _ _
end TaxLaw.SectionDecisionsLaw
