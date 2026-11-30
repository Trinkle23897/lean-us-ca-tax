import TaxLaw.StatuteFormats
import TaxLaw.RedemptionCost
import TaxLaw.RedemptionError
import TaxLaw.RedemptionPlan
import TaxLaw.Secured
import TaxLaw.SeparatedRedemption

namespace TaxLaw.SectionDecisionsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)
open SectionRule (governed asserted)

inductive EnactOwnerRedemptionInput where
  | readCA_4105_1 («inScope» : Bool)
  | readCA_4105 («inScope» : Bool)
  | readCA_4110 («inScope» : Bool)
  | readCA_4158 («input» : TaxLaw.OwnerRedemption.Parcels)
  | readCA_4222 («later» : Bool) («noFault» : Bool) («full» : Bool) («phys» : TaxLaw.OwnerRedemption.Moment) («power» : TaxLaw.OwnerRedemption.Moment) («june30» : TaxLaw.OwnerRedemption.Moment)
  | readCA_4223 («inScope» : Bool)
  deriving Repr, ToJson, FromJson

inductive EnactOwnerRedemptionValue where
  | instruction (value : SourceReading.Decision (String))
  | outCA_4158 (value : SourceReading.Decision (Except String Nat))
  | test (value : SourceReading.Decision (Bool))
  deriving Repr, ToJson, DecidableEq

def enactOwnerRedemptionPlan : EnactOwnerRedemptionInput → Plan EnactOwnerRedemptionValue
  | .readCA_4105_1 x =>
    ⟨"4105.1",[SingleDecisionsLaw.singleArticle OwnerRedemption.estimate.rule .instruction
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_4105 x =>
    ⟨"4105",[SingleDecisionsLaw.singleArticle OwnerRedemption.collector.rule .instruction
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_4110 x =>
    ⟨"4110",[SingleDecisionsLaw.singleArticle OwnerRedemption.indexDefault.rule .instruction
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_4158 x =>
    ⟨"4158",[SingleDecisionsLaw.singleArticle OwnerRedemption.creditsForPart.rule .outCA_4158
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_4222 x1 x2 x3 x4 x5 x6 =>
    ⟨"4222",[SingleDecisionsLaw.singleArticle OwnerRedemption.mayRestore.rule .test
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) (x1,x2,x3,x4,x5,x6))]⟩
  | .readCA_4223 x =>
    ⟨"4223",[SingleDecisionsLaw.singleArticle OwnerRedemption.planPayment.rule .instruction
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩

def enactOwnerRedemptionRule := readPlan enactOwnerRedemptionPlan
theorem enactOwnerRedemption_cases (k : String) (x : EnactOwnerRedemptionInput) (v : Judgments EnactOwnerRedemptionValue) :
    resolve (enactOwnerRedemptionRule k) x = some v ↔ permits (enactOwnerRedemptionRule k) x v :=
  prescribed_effect _ _ _
end TaxLaw.SectionDecisionsLaw
