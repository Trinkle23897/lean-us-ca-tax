import TaxLaw.StatuteFormats
import TaxLaw.AssetRules
import TaxLaw.StateGains

namespace TaxLaw.SectionDecisionsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)
open SectionRule (governed asserted)

inductive EnactAssetsInput where
  | readCA_18151_5 («input» : TaxLaw.Assets.Provisions)
  | readCA_18151_9 («input» : TaxLaw.Assets.Provisions)
  | readCA_18154 («input» : Bool × Nat)
  | readCA_18155_5 («input» : Nat)
  | readCA_18155_6 («input» : Nat × Nat)
  | readCA_18177 («input» : Bool)
  | readCA_18181 («input» : TaxLaw.Assets.Provisions)
  deriving Repr, ToJson, FromJson

inductive EnactAssetsValue where
  | test (value : SourceReading.Decision (Bool))
  | instruction (value : SourceReading.Decision (String))
  | outCA_18155_5 (value : SourceReading.Decision (TaxLaw.Assets.HoldingEffect))
  | amountOrCount (value : SourceReading.Decision (Nat))
  deriving Repr, ToJson, DecidableEq

def enactAssetsPlan : EnactAssetsInput → Plan EnactAssetsValue
  | .readCA_18151_5 x =>
    ⟨"18151.5",[SingleDecisionsLaw.singleArticle Assets.preferred.rule .test
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_18151_9 x =>
    ⟨"18151.9",[SingleDecisionsLaw.singleArticle Assets.patentAmendment.rule .test
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_18154 x =>
    ⟨"18154",[SingleDecisionsLaw.singleArticle Assets.sanBruno.rule .instruction
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_18155_5 x =>
    ⟨"18155.5",[SingleDecisionsLaw.singleArticle Assets.stateTack.rule .outCA_18155_5
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_18155_6 x =>
    ⟨"18155.6",[SingleDecisionsLaw.singleArticle Assets.references.rule .amountOrCount
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_18177 x =>
    ⟨"18177",[SingleDecisionsLaw.singleArticle Assets.exemptBond.rule .test
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_18181 x =>
    ⟨"18181",[SingleDecisionsLaw.singleArticle Assets.passive.rule .test
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩

def enactAssetsRule := readPlan enactAssetsPlan
theorem enactAssets_cases (k : String) (x : EnactAssetsInput) (v : Judgments EnactAssetsValue) :
    resolve (enactAssetsRule k) x = some v ↔ permits (enactAssetsRule k) x v :=
  prescribed_effect _ _ _
end TaxLaw.SectionDecisionsLaw
