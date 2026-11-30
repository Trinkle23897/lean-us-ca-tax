import TaxLaw.StatuteFormats
import TaxLaw.AircraftRoll
import TaxLaw.HorseScope
import TaxLaw.HorseTax
import TaxLaw.IndividualRules
import TaxLaw.MobileHomes
import TaxLaw.PropertyAdvice
import TaxLaw.Secured

namespace TaxLaw.SectionDecisionsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)
open SectionRule (governed asserted)

inductive EnactSpecialAssetsInput where
  | readCA_5301 («inScope» : Bool)
  | readCA_5391 («year» : Nat) («a» : TaxLaw.SpecialAssets.Aircraft)
  | readCA_5392 («inScope» : Bool)
  | readCA_5451 («cityHere» : Bool) («hasSchools» : Bool) («amount» : Nat)
  | readCA_5452 («input» : Nat)
  | readCA_5453 («input» : Nat)
  | readCA_5456 («inScope» : Bool)
  | readCA_5720_5 («input» : List Nat)
  | readCA_5720 («chargeForService» : Nat)
  | readCA_5721 («year» : Nat) («h» : TaxLaw.SpecialAssets.History)
  | readCA_5761 («year» : Nat) («h» : TaxLaw.SpecialAssets.History)
  | readCA_5762 («year» : Nat) («closed» : List TaxLaw.Date)
  | readCA_5763 («taxDollars» : Nat) («due» : TaxLaw.Secured.Moment) («paid» : TaxLaw.Secured.Moment)
  | readCA_5781 («inScope» : Bool)
  | readCA_5782 («deadline» : TaxLaw.Secured.Moment) («filed» : TaxLaw.Secured.Moment)
  | readCA_5800 («inScope» : Bool)
  | readCA_5811 («input» : TaxLaw.SpecialAssets.Manufactured)
  | readCA_5840 («inScope» : Bool)
  | readCA_5900 («inScope» : Bool)
  | readCA_5902 («inScope» : Bool)
  | readCA_5903 («appointed5904» : Bool)
  | readCA_5908 («requested» : Bool)
  deriving Repr, ToJson, FromJson

inductive EnactSpecialAssetsValue where
  | instruction (value : SourceReading.Decision (String))
  | outCA_5391 (value : SourceReading.Decision (Option (Except String TaxLaw.SpecialAssets.AirRoll)))
  | outCA_5451 (value : SourceReading.Decision (Option TaxLaw.SpecialAssets.Twelfths))
  | outCA_5452 (value : SourceReading.Decision (TaxLaw.SpecialAssets.Twelfths))
  | amountOrCount (value : SourceReading.Decision (Nat))
  | outCA_5721 (value : SourceReading.Decision (Option TaxLaw.SpecialAssets.TaxSystem))
  | outCA_5761 (value : SourceReading.Decision (TaxLaw.SpecialAssets.Base × TaxLaw.Secured.Moment))
  | outCA_5762 (value : SourceReading.Decision (Option TaxLaw.Secured.Moment))
  | test (value : SourceReading.Decision (Bool))
  | outCA_5811 (value : SourceReading.Decision (Except String TaxLaw.SpecialAssets.UnitBill))
  deriving Repr, ToJson, DecidableEq

def enactSpecialAssetsPlan : EnactSpecialAssetsInput → Plan EnactSpecialAssetsValue
  | .readCA_5301 x =>
    ⟨"5301",[SingleDecisionsLaw.singleArticle SpecialAssets.uniform.rule .instruction
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_5391 x1 x2 =>
    ⟨"5391",[SingleDecisionsLaw.singleArticle SpecialAssets.personalRate.rule .outCA_5391
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) (x1,x2))]⟩
  | .readCA_5392 x =>
    ⟨"5392",[SingleDecisionsLaw.singleArticle SpecialAssets.personalCollection.rule .instruction
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_5451 x1 x2 x3 =>
    ⟨"5451",[SingleDecisionsLaw.singleArticle SpecialAssets.situsShares.rule .outCA_5451
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) (x1,x2,x3))]⟩
  | .readCA_5452 x =>
    ⟨"5452",[SingleDecisionsLaw.singleArticle SpecialAssets.inside.rule .outCA_5452
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_5453 x =>
    ⟨"5453",[SingleDecisionsLaw.singleArticle SpecialAssets.outside.rule .outCA_5452
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_5456 x =>
    ⟨"5456",[SingleDecisionsLaw.singleArticle SpecialAssets.supplyDetails.rule .instruction
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_5720_5 x =>
    ⟨"5720.5",[SingleDecisionsLaw.singleArticle SpecialAssets.highest.rule .amountOrCount
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_5720 x =>
    ⟨"5720",[SingleDecisionsLaw.singleArticle SpecialAssets.fee.rule .amountOrCount
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_5721 x1 x2 =>
    ⟨"5721",[SingleDecisionsLaw.singleArticle SpecialAssets.instead.rule .outCA_5721
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) (x1,x2))]⟩
  | .readCA_5761 x1 x2 =>
    ⟨"5761",[SingleDecisionsLaw.singleArticle SpecialAssets.horseDue.rule .outCA_5761
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) (x1,x2))]⟩
  | .readCA_5762 x1 x2 =>
    ⟨"5762",[SingleDecisionsLaw.singleArticle SpecialAssets.unpaid.rule .outCA_5762
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) (x1,x2))]⟩
  | .readCA_5763 x1 x2 x3 =>
    ⟨"5763",[SingleDecisionsLaw.singleArticle SpecialAssets.penalties.rule .amountOrCount
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) (x1,x2,x3))]⟩
  | .readCA_5781 x =>
    ⟨"5781",[SingleDecisionsLaw.singleArticle SpecialAssets.forms.rule .instruction
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_5782 x1 x2 =>
    ⟨"5782",[SingleDecisionsLaw.singleArticle SpecialAssets.timelyReport.rule .test
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) (x1,x2))]⟩
  | .readCA_5800 x =>
    ⟨"5800",[SingleDecisionsLaw.singleArticle SpecialAssets.title.rule .instruction
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_5811 x =>
    ⟨"5811",[SingleDecisionsLaw.singleArticle SpecialAssets.areaLevy.rule .outCA_5811
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_5840 x =>
    ⟨"5840",[SingleDecisionsLaw.singleArticle SpecialAssets.boardForms.rule .instruction
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_5900 x =>
    ⟨"5900",[SingleDecisionsLaw.singleArticle SpecialAssets.rightsTitle.rule .instruction
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_5902 x =>
    ⟨"5902",[SingleDecisionsLaw.singleArticle SpecialAssets.administer.rule .instruction
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_5903 x =>
    ⟨"5903",[SingleDecisionsLaw.singleArticle SpecialAssets.definedAdvocate.rule .test
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_5908 x =>
    ⟨"5908",[SingleDecisionsLaw.singleArticle SpecialAssets.training.rule .test
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩

def enactSpecialAssetsRule := readPlan enactSpecialAssetsPlan
theorem enactSpecialAssets_cases (k : String) (x : EnactSpecialAssetsInput) (v : Judgments EnactSpecialAssetsValue) :
    resolve (enactSpecialAssetsRule k) x = some v ↔ permits (enactSpecialAssetsRule k) x v :=
  prescribed_effect _ _ _
end TaxLaw.SectionDecisionsLaw
