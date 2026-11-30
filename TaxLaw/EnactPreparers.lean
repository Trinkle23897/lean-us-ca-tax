import TaxLaw.StatuteFormats
import TaxLaw.AssessmentPriorities
import TaxLaw.IndividualRules
import TaxLaw.IssuerFailures
import TaxLaw.ReportingCharges
import TaxLaw.ThirdPartyCharges

namespace TaxLaw.SectionDecisionsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)
open SectionRule (governed asserted)

inductive EnactPreparersInput where
  | readCA_19177 («input» : TaxLaw.Preparers.Promoted)
  | readCA_19181 («input» : Nat × Option Nat)
  | readUS_6685 («input» : TaxLaw.Preparers.Failure)
  | readUS_6686 («input» : Nat × Nat)
  | readUS_6690 («input» : TaxLaw.Preparers.Failure)
  | readUS_6692 («input» : TaxLaw.Preparers.Failure)
  | readUS_6720B («input» : TaxLaw.Date × Bool × Bool)
  deriving Repr, ToJson, FromJson

inductive EnactPreparersValue where
  | amountOrCount (value : SourceReading.Decision (Nat))
  deriving Repr, ToJson, DecidableEq

def enactPreparersPlan : EnactPreparersInput → Plan EnactPreparersValue
  | .readCA_19177 x =>
    ⟨"19177",[SingleDecisionsLaw.singleArticle Preparers.spreadCA.rule .amountOrCount
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_19181 x =>
    ⟨"19181",[SingleDecisionsLaw.singleArticle Preparers.discountCA.rule .amountOrCount
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readUS_6685 x =>
    ⟨"US:6685",[SingleDecisionsLaw.singleArticle Preparers.willfulPublicRefusal.rule .amountOrCount
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readUS_6686 x =>
    ⟨"US:6686",[SingleDecisionsLaw.singleArticle Preparers.foreignSalesMissing.rule .amountOrCount
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readUS_6690 x =>
    ⟨"US:6690",[SingleDecisionsLaw.singleArticle Preparers.statementsWillfullyFalseOrWithheld.rule .amountOrCount
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readUS_6692 x =>
    ⟨"US:6692",[SingleDecisionsLaw.singleArticle Preparers.missingActuarial.rule .amountOrCount
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readUS_6720B x =>
    ⟨"US:6720B",[SingleDecisionsLaw.singleArticle Preparers.donated.rule .amountOrCount
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩

def enactPreparersRule := readPlan enactPreparersPlan
theorem enactPreparers_cases (k : String) (x : EnactPreparersInput) (v : Judgments EnactPreparersValue) :
    resolve (enactPreparersRule k) x = some v ↔ permits (enactPreparersRule k) x v :=
  prescribed_effect _ _ _
end TaxLaw.SectionDecisionsLaw
