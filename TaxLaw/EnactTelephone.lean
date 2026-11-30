import TaxLaw.StatuteResult
import TaxLaw.MobileOffsets
import TaxLaw.ServiceLines
import TaxLaw.TelephoneFunds

namespace TaxLaw.SectionDecisionsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)
open SectionRule (governed asserted)

inductive EnactTelephoneInput where
  | readCA_41001 («inScope» : Bool)
  | readCA_41004 («input» : Bool)
  | readCA_41040 («subjectSupplierOrSellerHere» : Bool)
  | readCA_41143_4 («input» : Bool × Bool × Nat)
  | readCA_41143 («input» : Nat)
  | readCA_41144 («input» : Bool × Bool)
  | readCA_42107 («amount» : Nat) («weights» : List Nat)
  deriving Repr, ToJson, FromJson

inductive EnactTelephoneValue where
  | instruction (value : SourceReading.Decision (String))
  | test (value : SourceReading.Decision (Bool))
  | outCA_41143_4 (value : SourceReading.Decision (Option (Nat × Nat × List Nat)))
  | amountOrCount (value : SourceReading.Decision (Nat))
  | outCA_42107 (value : SourceReading.Decision (Option (List Nat × Nat)))
  deriving Repr, ToJson, DecidableEq

def enactTelephonePlan : EnactTelephoneInput → Plan EnactTelephoneValue
  | .readCA_41001 x =>
    ⟨"41001",[SingleDecisionsLaw.singleArticle Telephone.name_41001.rule .instruction
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_41004 x =>
    ⟨"41004",[SingleDecisionsLaw.singleArticle Telephone.department_41004.rule .instruction
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_41040 x =>
    ⟨"41040",[SingleDecisionsLaw.singleArticle Telephone.enroll_41040.rule .test
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_41143_4 x =>
    ⟨"41143.4",[SingleDecisionsLaw.singleArticle Telephone.enhanced_41143_4.rule .outCA_41143_4
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_41143 x =>
    ⟨"41143",[SingleDecisionsLaw.singleArticle Telephone.omissions_41143.rule .amountOrCount
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_41144 x =>
    ⟨"41144",[SingleDecisionsLaw.singleArticle Telephone.certificate_41144.rule .test
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_42107 x1 x2 =>
    ⟨"42107",[SingleDecisionsLaw.singleArticle Telephone.prorate_42107.rule .outCA_42107
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) (x1,x2))]⟩

def enactTelephoneRule := readPlan enactTelephonePlan
theorem enactTelephone_cases (k : String) (x : EnactTelephoneInput) (v : Judgments EnactTelephoneValue) :
    resolve (enactTelephoneRule k) x = some v ↔ permits (enactTelephoneRule k) x v :=
  prescribed_effect _ _ _
end TaxLaw.SectionDecisionsLaw
