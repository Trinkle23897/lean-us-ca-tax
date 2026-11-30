import TaxLaw.StatuteResult
import TaxLaw.AssessorTypes
import TaxLaw.BusinessAppraisal
import TaxLaw.CountyDocuments
import TaxLaw.IndividualRules
import TaxLaw.ReliefDeferral

namespace TaxLaw.SectionDecisionsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)
open SectionRule (governed asserted)

inductive EnactParcelInput where
  | readCA_102 («input» : Unit)
  | readCA_108 («boardRequiredUnderConstitutionOrLaw» : Bool)
  | readCA_128 («countyAssessingOfficerAnyTitle» : Bool)
  | readCA_169 («input» : Unit)
  | readCA_194_8 («input» : Unit)
  | readCA_194_9 («unusedField1» : TaxLaw.Parcel.Damaged) («unusedField2» : TaxLaw.Parcel.Deferral) («ordinanceCurrent75UnpaidNondelinquent» : Bool) («mailed» : TaxLaw.Date) («delinquent» : TaxLaw.Date)
  | readCA_195 («input» : Unit)
  | readCA_219 («input» : Nat × TaxLaw.Parcel.Stock)
  deriving Repr, ToJson, FromJson

inductive EnactParcelValue where
  | instruction (value : SourceReading.Decision (String))
  | test (value : SourceReading.Decision (Bool))
  | outCA_194_9 (value : SourceReading.Decision (TaxLaw.Date))
  deriving Repr, ToJson, DecidableEq

def enactParcelPlan : EnactParcelInput → Plan EnactParcelValue
  | .readCA_102 x =>
    ⟨"102",[SingleDecisionsLaw.singleArticle Parcel.doubleTax.rule .instruction
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_108 x =>
    ⟨"108",[SingleDecisionsLaw.singleArticle Parcel.authorityRoll.rule .test
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_128 x =>
    ⟨"128",[SingleDecisionsLaw.singleArticle Parcel.assessor.rule .test
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_169 x =>
    ⟨"169",[SingleDecisionsLaw.singleArticle Parcel.uniformity.rule .instruction
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_194_8 x =>
    ⟨"194.8",[SingleDecisionsLaw.singleArticle Parcel.auditRight.rule .instruction
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_194_9 x1 x2 x3 x4 x5 =>
    ⟨"194.9",[SingleDecisionsLaw.singleArticle Parcel.supplementalDelay.rule .outCA_194_9
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) (x1,x2,x3,x4,x5))]⟩
  | .readCA_195 x =>
    ⟨"195",[SingleDecisionsLaw.singleArticle Parcel.procedureGuidance.rule .instruction
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_219 x =>
    ⟨"219",[SingleDecisionsLaw.singleArticle Parcel.taxFreeStock.rule .instruction
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩

def enactParcelRule := readPlan enactParcelPlan
theorem enactParcel_cases (k : String) (x : EnactParcelInput) (v : Judgments EnactParcelValue) :
    resolve (enactParcelRule k) x = some v ↔ permits (enactParcelRule k) x v :=
  prescribed_effect _ _ _
end TaxLaw.SectionDecisionsLaw
