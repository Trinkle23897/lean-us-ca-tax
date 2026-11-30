import TaxLaw.StatuteFormats
import TaxLaw.HarrisKatz
import TaxLaw.OldRemission
import TaxLaw.RevenueOffense
import TaxLaw.TaxDelivery

namespace TaxLaw.SectionDecisionsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)
open SectionRule (governed asserted)

inductive EnactTraderRightsInput where
  | readUS_7524 («input» : TaxLaw.TraderRights.Uncollected)
  | readCA_19730 («input» : Bool)
  | readCA_7070 («input» : Bool)
  | readCA_7080 («input» : Unit)
  | readCA_7153_5 («input» : Bool × List Nat)
  deriving Repr, ToJson, FromJson

inductive EnactTraderRightsValue where
  | outUS_7524 (value : SourceReading.Decision (Nat × String))
  | instruction (value : SourceReading.Decision (String))
  | outCA_7153_5 (value : SourceReading.Decision (String × Nat × Nat × List Nat))
  deriving Repr, ToJson, DecidableEq

def enactTraderRightsPlan : EnactTraderRightsInput → Plan EnactTraderRightsValue
  | .readUS_7524 x =>
    ⟨"US:7524",[SingleDecisionsLaw.singleArticle TraderRights.debtNotice.rule .outUS_7524
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_19730 x =>
    ⟨"19730",[SingleDecisionsLaw.singleArticle TraderRights.personalProgram.rule .instruction
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_7070 x =>
    ⟨"7070",[SingleDecisionsLaw.singleArticle TraderRights.operate.rule .instruction
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_7080 x =>
    ⟨"7080",[SingleDecisionsLaw.singleArticle TraderRights.rightsName.rule .instruction
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_7153_5 x =>
    ⟨"7153.5",[SingleDecisionsLaw.singleArticle TraderRights.exceeds.rule .outCA_7153_5
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩

def enactTraderRightsRule := readPlan enactTraderRightsPlan
theorem enactTraderRights_cases (k : String) (x : EnactTraderRightsInput) (v : Judgments EnactTraderRightsValue) :
    resolve (enactTraderRightsRule k) x = some v ↔ permits (enactTraderRightsRule k) x v :=
  prescribed_effect _ _ _
end TaxLaw.SectionDecisionsLaw
