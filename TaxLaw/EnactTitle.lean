import TaxLaw.StatuteResult
import TaxLaw.Title
import TaxLaw.TitleReport

namespace TaxLaw.SectionDecisionsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)
open SectionRule (governed asserted)

inductive EnactTitleInput where
  | readCA_481 («permitted408» : Bool)
  | readCA_485 («input» : Bool × Bool)
  | readCA_62_11 («input» : Bool × Bool)
  | readCA_67 («input» : Bool × Bool)
  deriving Repr, ToJson, FromJson

inductive EnactTitleValue where
  | outCA_481 (value : SourceReading.Decision (String × Bool))
  | instruction (value : SourceReading.Decision (String))
  | test (value : SourceReading.Decision (Bool))
  deriving Repr, ToJson, DecidableEq

def enactTitlePlan : EnactTitleInput → Plan EnactTitleValue
  | .readCA_481 x =>
    ⟨"481",[SingleDecisionsLaw.singleArticle Title.confidentiality.rule .outCA_481
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_485 x =>
    ⟨"485",[SingleDecisionsLaw.singleArticle Title.nonresponse.rule .instruction
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_62_11 x =>
    ⟨"62.11",[SingleDecisionsLaw.singleArticle Title.redeem.rule .instruction
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_67 x =>
    ⟨"67",[SingleDecisionsLaw.singleArticle Title.purchase.rule .test
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩

def enactTitleRule := readPlan enactTitlePlan
theorem enactTitle_cases (k : String) (x : EnactTitleInput) (v : Judgments EnactTitleValue) :
    resolve (enactTitleRule k) x = some v ↔ permits (enactTitleRule k) x v :=
  prescribed_effect _ _ _
end TaxLaw.SectionDecisionsLaw
