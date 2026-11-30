import TaxLaw.StatuteFormats
import TaxLaw.PhysicalMaterials
import TaxLaw.PlaneTax

namespace TaxLaw.SectionDecisionsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)
open SectionRule (governed asserted)

inductive EnactAssetSitusInput where
  | readCA_1151 («input» : TaxLaw.AssetSitus.Airport)
  | readCA_982 («undividedEstate» : Bool) («paidByNamedParty» : Bool) («taxes» : Nat) («interest» : Nat) («total» : Nat)
  | readCA_985 («toll» : Bool) («counties» : Nat) («full» : Nat)
  deriving Repr, ToJson, FromJson

inductive EnactAssetSitusValue where
  | outCA_1151 (value : SourceReading.Decision (Except String TaxLaw.AssetSitus.Allocated))
  | outCA_982 (value : SourceReading.Decision (Option TaxLaw.AssetSitus.Allocated))
  deriving Repr, ToJson, DecidableEq

def enactAssetSitusPlan : EnactAssetSitusInput → Plan EnactAssetSitusValue
  | .readCA_1151 x =>
    ⟨"1151",[SingleDecisionsLaw.singleArticle AssetSitus.regularPresence.rule .outCA_1151
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_982 x1 x2 x3 x4 x5 =>
    ⟨"982",[SingleDecisionsLaw.singleArticle AssetSitus.coHeirs.rule .outCA_982
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) (x1,x2,x3,x4,x5))]⟩
  | .readCA_985 x1 x2 x3 =>
    ⟨"985",[SingleDecisionsLaw.singleArticle AssetSitus.bridge.rule .outCA_982
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) (x1,x2,x3))]⟩

def enactAssetSitusRule := readPlan enactAssetSitusPlan
theorem enactAssetSitus_cases (k : String) (x : EnactAssetSitusInput) (v : Judgments EnactAssetSitusValue) :
    resolve (enactAssetSitusRule k) x = some v ↔ permits (enactAssetSitusRule k) x v :=
  prescribed_effect _ _ _
end TaxLaw.SectionDecisionsLaw
