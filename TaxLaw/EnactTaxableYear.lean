import TaxLaw.StatuteFormats
import TaxLaw.BoardPowers
import TaxLaw.IncomeDisbursements

namespace TaxLaw.SectionDecisionsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)
open SectionRule (governed asserted)

inductive EnactTaxableYearInput where
  | readCA_19506 («input» : Unit)
  | readCA_19520 («authorityToCollectAsUnpaidIncomeTax» : Bool) («override» : Bool)
  | readCA_19526 («input» : Unit)
  | readCA_19529 («chapter9ArraignmentOrCharges» : Bool) («licensedOrUnlawfulContractor» : Bool)
  | readCA_19581 («input» : Unit)
  | readCA_19602 («input» : TaxLaw.TaxableYear.PaymentSource)
  | readCA_19605 («input» : TaxLaw.TaxableYear.PaymentSource)
  | readCA_19607 («input» : TaxLaw.TaxableYear.PaymentSource)
  deriving Repr, ToJson, FromJson

inductive EnactTaxableYearValue where
  | instruction (value : SourceReading.Decision (String))
  | outCA_19602 (value : SourceReading.Decision (TaxLaw.TaxableYear.Routed))
  | outCA_19607 (value : SourceReading.Decision (Option TaxLaw.TaxableYear.Routed))
  deriving Repr, ToJson, DecidableEq

def enactTaxableYearPlan : EnactTaxableYearInput → Plan EnactTaxableYearValue
  | .readCA_19506 x =>
    ⟨"19506",[SingleDecisionsLaw.singleArticle TaxableYear.deputies.rule .instruction
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_19520 x1 x2 =>
    ⟨"19520",[SingleDecisionsLaw.singleArticle TaxableYear.relatedEnforcement.rule .instruction
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) (x1,x2))]⟩
  | .readCA_19526 x =>
    ⟨"19526",[SingleDecisionsLaw.singleArticle TaxableYear.crossFile.rule .instruction
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_19529 x1 x2 =>
    ⟨"19529",[SingleDecisionsLaw.singleArticle TaxableYear.contractor.rule .instruction
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) (x1,x2))]⟩
  | .readCA_19581 x =>
    ⟨"19581",[SingleDecisionsLaw.singleArticle TaxableYear.simpleReason.rule .instruction
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_19602 x =>
    ⟨"19602",[SingleDecisionsLaw.singleArticle TaxableYear.personalPart.rule .outCA_19602
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_19605 x =>
    ⟨"19605",[SingleDecisionsLaw.singleArticle TaxableYear.specifiedCosts.rule .outCA_19602
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_19607 x =>
    ⟨"19607",[SingleDecisionsLaw.singleArticle TaxableYear.specialPart.rule .outCA_19607
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩

def enactTaxableYearRule := readPlan enactTaxableYearPlan
theorem enactTaxableYear_cases (k : String) (x : EnactTaxableYearInput) (v : Judgments EnactTaxableYearValue) :
    resolve (enactTaxableYearRule k) x = some v ↔ permits (enactTaxableYearRule k) x v :=
  prescribed_effect _ _ _
end TaxLaw.SectionDecisionsLaw
