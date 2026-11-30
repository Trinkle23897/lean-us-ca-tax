import TaxLaw.StatuteFormats
import TaxLaw.DirectoryDuties
import TaxLaw.DistributionStatus
import TaxLaw.ForfeitureClaims
import TaxLaw.HealthFundShares
import TaxLaw.TradeViolations
import TaxLaw.UntaxedTransfers

namespace TaxLaw.SectionDecisionsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)
open SectionRule (governed asserted)

inductive EnactStampedInput where
  | readCA_30001 («inScope» : Bool)
  | readCA_30102_5 («input» : TaxLaw.Stamped.Transaction)
  | readCA_30103 («input» : TaxLaw.Stamped.Transaction)
  | readCA_30104 («input» : TaxLaw.Stamped.Transaction)
  | readCA_30105_5 («input» : TaxLaw.Stamped.Transaction)
  | readCA_30105 («input» : TaxLaw.Stamped.Transaction)
  | readCA_30106 («input» : TaxLaw.Stamped.Transaction)
  | readCA_30107 («event» : TaxLaw.Stamped.Event) («due» : Nat)
  | readCA_30131 («inScope» : Bool)
  | readCA_30166_1 («inScope» : Bool)
  | readCA_30448 («inScope» : Bool)
  | readCA_30473 («listedFraudulentActs» : Bool) («evasionPurpose» : Bool)
  | readCA_30480 («requiredApproval» : Bool) («requisiteIntent» : Bool) («rollingTaxLiabilityDollars» : Nat)
  deriving Repr, ToJson, FromJson

inductive EnactStampedValue where
  | instruction (value : SourceReading.Decision (String))
  | outCA_30102_5 (value : SourceReading.Decision (Except String TaxLaw.Stamped.Effects))
  | amountOrCount (value : SourceReading.Decision (Nat))
  | outCA_30473 (value : SourceReading.Decision (Option (Nat × Nat × List Nat)))
  deriving Repr, ToJson, DecidableEq

def enactStampedPlan : EnactStampedInput → Plan EnactStampedValue
  | .readCA_30001 x =>
    ⟨"30001",[SingleDecisionsLaw.singleArticle Stamped.designation_30001.rule .instruction
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_30102_5 x =>
    ⟨"30102.5",[SingleDecisionsLaw.singleArticle Stamped.relief_30102_5.rule .outCA_30102_5
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_30103 x =>
    ⟨"30103",[SingleDecisionsLaw.singleArticle Stamped.relief_30103.rule .outCA_30102_5
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_30104 x =>
    ⟨"30104",[SingleDecisionsLaw.singleArticle Stamped.relief_30104.rule .outCA_30102_5
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_30105_5 x =>
    ⟨"30105.5",[SingleDecisionsLaw.singleArticle Stamped.relief_30105_5.rule .outCA_30102_5
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_30105 x =>
    ⟨"30105",[SingleDecisionsLaw.singleArticle Stamped.relief_30105.rule .outCA_30102_5
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_30106 x =>
    ⟨"30106",[SingleDecisionsLaw.singleArticle Stamped.relief_30106.rule .outCA_30102_5
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_30107 x1 x2 =>
    ⟨"30107",[SingleDecisionsLaw.singleArticle Stamped.consumer_30107.rule .amountOrCount
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) (x1,x2))]⟩
  | .readCA_30131 x =>
    ⟨"30131",[SingleDecisionsLaw.singleArticle Stamped.children_30131.rule .instruction
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_30166_1 x =>
    ⟨"30166.1",[SingleDecisionsLaw.singleArticle Stamped.labor_30166_1.rule .instruction
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_30448 x =>
    ⟨"30448",[SingleDecisionsLaw.singleArticle Stamped.remedy_30448.rule .instruction
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_30473 x1 x2 =>
    ⟨"30473",[SingleDecisionsLaw.singleArticle Stamped.defraud_30473.rule .outCA_30473
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) (x1,x2))]⟩
  | .readCA_30480 x1 x2 x3 =>
    ⟨"30480",[SingleDecisionsLaw.singleArticle Stamped.enhanced_30480.rule .outCA_30473
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) (x1,x2,x3))]⟩

def enactStampedRule := readPlan enactStampedPlan
theorem enactStamped_cases (k : String) (x : EnactStampedInput) (v : Judgments EnactStampedValue) :
    resolve (enactStampedRule k) x = some v ↔ permits (enactStampedRule k) x v :=
  prescribed_effect _ _ _
end TaxLaw.SectionDecisionsLaw
