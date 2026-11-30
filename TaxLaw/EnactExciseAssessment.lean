import TaxLaw.StatuteResult
import TaxLaw.DifferentLiens
import TaxLaw.FuelReturns
import TaxLaw.IndividualRules
import TaxLaw.TwoPetitions

namespace TaxLaw.SectionDecisionsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)
open SectionRule (governed asserted)

inductive EnactExciseAssessmentInput where
  | readCA_30213 («certified» : Bool) («a» : TaxLaw.ExciseSecurity.Amounts)
  | readCA_30215 («penalRuleApplies» : Bool)
  | readCA_60201_2 («cashRequired» : Bool) («elected» : Bool) («eft» : Bool) («defaulted» : Bool) («period» : TaxLaw.Date) («agreedDate» : Option TaxLaw.Date) («holidays» : List TaxLaw.Date)
  | readCA_60364 («input» : Bool × TaxLaw.ExciseSecurity.Amounts)
  | readCA_60366 («input» : Bool)
  | readCA_7730 («input» : Bool × TaxLaw.ExciseSecurity.Amounts)
  | readCA_7732 («input» : Bool)
  deriving Repr, ToJson, FromJson

inductive EnactExciseAssessmentValue where
  | outCA_30213 (value : SourceReading.Decision (Option (Nat × String)))
  | test (value : SourceReading.Decision (Bool))
  | outCA_60201_2 (value : SourceReading.Decision (Bool × Option TaxLaw.Date × Bool))
  deriving Repr, ToJson, DecidableEq

def enactExciseAssessmentPlan : EnactExciseAssessmentInput → Plan EnactExciseAssessmentValue
  | .readCA_30213 x1 x2 =>
    ⟨"30213",[SingleDecisionsLaw.singleArticle ExciseAssessment.certified_30213.rule .outCA_30213
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) (x1,x2))]⟩
  | .readCA_30215 x =>
    ⟨"30215",[SingleDecisionsLaw.singleArticle ExciseAssessment.penal_30215.rule .test
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_60201_2 x1 x2 x3 x4 x5 x6 x7 =>
    ⟨"60201.2",[SingleDecisionsLaw.singleArticle ExciseAssessment.elect_60201_2.rule .outCA_60201_2
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) (x1,x2,x3,x4,x5,x6,x7))]⟩
  | .readCA_60364 x =>
    ⟨"60364",[SingleDecisionsLaw.singleArticle ExciseAssessment.certified_60364.rule .outCA_30213
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_60366 x =>
    ⟨"60366",[SingleDecisionsLaw.singleArticle ExciseAssessment.penal_60366.rule .test
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_7730 x =>
    ⟨"7730",[SingleDecisionsLaw.singleArticle ExciseAssessment.certified_7730.rule .outCA_30213
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_7732 x =>
    ⟨"7732",[SingleDecisionsLaw.singleArticle ExciseAssessment.penal_7732.rule .test
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩

def enactExciseAssessmentRule := readPlan enactExciseAssessmentPlan
theorem enactExciseAssessment_cases (k : String) (x : EnactExciseAssessmentInput) (v : Judgments EnactExciseAssessmentValue) :
    resolve (enactExciseAssessmentRule k) x = some v ↔ permits (enactExciseAssessmentRule k) x v :=
  prescribed_effect _ _ _
end TaxLaw.SectionDecisionsLaw
