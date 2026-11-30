import TaxLaw.StatuteFormats
import TaxLaw.IndividualRules
import TaxLaw.LendersAndOrdinaryItems
import TaxLaw.PartBasis
import TaxLaw.PartContinuity
import TaxLaw.PartEntities
import TaxLaw.PartMeaning
import TaxLaw.PartsAndChapters
import TaxLaw.TiesToEarlierLaw

namespace TaxLaw.SectionDecisionsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)
open SectionRule (governed asserted)

inductive EnactConformFromCA_23039Input where
  | readCA_23039 («input» : Bool × Bool × Bool)
  | readCA_23040 («input» : TaxLaw.Conform.CompanySource)
  | readCA_23043_5 («input» : Bool × Nat × Nat)
  | readCA_23044 («input» : TaxLaw.Conform.Institution × Bool × Bool)
  | readCA_23045_1 («input» : TaxLaw.Conform.BasisFacts)
  | readCA_23045_2 («input» : TaxLaw.Conform.BasisFacts)
  | readCA_23045_3 («input» : TaxLaw.Conform.BasisFacts)
  | readCA_23045_4 («input» : TaxLaw.Conform.BasisFacts)
  | readCA_23045_5 («input» : TaxLaw.Conform.Savings)
  | readCA_23048 («input» : TaxLaw.Conform.MortgagePool)
  | readCA_23050 («input» : Bool × TaxLaw.Conform.TaxPart)
  | readCA_23051 («input» : California.Date)
  | readCA_23053 («input» : TaxLaw.Conform.PriorItem × TaxLaw.Date × TaxLaw.Date)
  | readCA_23056 («input» : String × String)
  | readCA_23059 («input» : Bool × Bool × Bool)
  deriving Repr, ToJson, FromJson

inductive EnactConformFromCA_23039Value where
  | instruction (value : SourceReading.Decision (String))
  | amountOrCount (value : SourceReading.Decision (Nat))
  | test (value : SourceReading.Decision (Bool))
  | outCA_23048 (value : SourceReading.Decision (String × Bool))
  | outCA_23050 (value : SourceReading.Decision (TaxLaw.Conform.TaxPart))
  | outCA_23051 (value : SourceReading.Decision (Nat × Nat × Nat × Bool))
  | outCA_23053 (value : SourceReading.Decision (TaxLaw.Conform.PriorItem × String))
  deriving Repr, ToJson, DecidableEq

def enactConformFromCA_23039Plan : EnactConformFromCA_23039Input → Plan EnactConformFromCA_23039Value
  | .readCA_23039 x =>
    ⟨"23039",[SingleDecisionsLaw.singleArticle Conform.banks.rule .instruction
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_23040 x =>
    ⟨"23040",[SingleDecisionsLaw.singleArticle Conform.caSource.rule .instruction
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_23043_5 x =>
    ⟨"23043.5",[SingleDecisionsLaw.singleArticle Conform.companyValueFloor.rule .amountOrCount
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_23044 x =>
    ⟨"23044",[SingleDecisionsLaw.singleArticle Conform.facility.rule .instruction
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_23045_1 x =>
    ⟨"23045.1",[SingleDecisionsLaw.singleArticle Conform.companySubstituted.rule .test
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_23045_2 x =>
    ⟨"23045.2",[SingleDecisionsLaw.singleArticle Conform.companyTransferred.rule .test
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_23045_3 x =>
    ⟨"23045.3",[SingleDecisionsLaw.singleArticle Conform.companyExchanged.rule .test
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_23045_4 x =>
    ⟨"23045.4",[SingleDecisionsLaw.singleArticle Conform.companyNonrecognition.rule .test
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_23045_5 x =>
    ⟨"23045.5",[SingleDecisionsLaw.singleArticle Conform.companyLender.rule .test
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_23048 x =>
    ⟨"23048",[SingleDecisionsLaw.singleArticle Conform.mortgagePool.rule .outCA_23048
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_23050 x =>
    ⟨"23050",[SingleDecisionsLaw.singleArticle Conform.companyDefinitions.rule .outCA_23050
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_23051 x =>
    ⟨"23051",[SingleDecisionsLaw.singleArticle Conform.previousCompany.rule .outCA_23051
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_23053 x =>
    ⟨"23053",[SingleDecisionsLaw.singleArticle Conform.repealCompany.rule .outCA_23053
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_23056 x =>
    ⟨"23056",[SingleDecisionsLaw.singleArticle Conform.companyHeading.rule .instruction
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_23059 x =>
    ⟨"23059",[SingleDecisionsLaw.singleArticle Conform.companyNotice.rule .instruction
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩

def enactConformFromCA_23039Rule := readPlan enactConformFromCA_23039Plan
theorem enactConformFromCA_23039_cases (k : String) (x : EnactConformFromCA_23039Input) (v : Judgments EnactConformFromCA_23039Value) :
    resolve (enactConformFromCA_23039Rule k) x = some v ↔ permits (enactConformFromCA_23039Rule k) x v :=
  prescribed_effect _ _ _
end TaxLaw.SectionDecisionsLaw
