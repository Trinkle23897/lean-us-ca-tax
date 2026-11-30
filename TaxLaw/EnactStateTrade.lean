import TaxLaw.StatuteFormats
import TaxLaw.EquipmentRecovery
import TaxLaw.ExciseDisclosures
import TaxLaw.VolumeReports

namespace TaxLaw.SectionDecisionsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)
open SectionRule (governed asserted)

inductive EnactStateTradeInput where
  | readCA_31201 («inScope» : Bool)
  | readCA_31203 («input» : TaxLaw.StateTrade.Rental)
  | readCA_32152 («inScope» : Bool)
  | readCA_32203 («inScope» : Bool)
  | readCA_32452_1 («input» : TaxLaw.StateTrade.Volume)
  | readCA_32552 («willfulEvadesOrAttempts» : Bool)
  deriving Repr, ToJson, FromJson

inductive EnactStateTradeValue where
  | instruction (value : SourceReading.Decision (String))
  | outCA_31203 (value : SourceReading.Decision (Except String TaxLaw.StateTrade.Estimate))
  | outCA_32452_1 (value : SourceReading.Decision (Except String TaxLaw.StateTrade.Report))
  | test (value : SourceReading.Decision (Bool))
  deriving Repr, ToJson, DecidableEq

def enactStateTradePlan : EnactStateTradeInput → Plan EnactStateTradeValue
  | .readCA_31201 x =>
    ⟨"31201",[SingleDecisionsLaw.singleArticle StateTrade.name_31201.rule .instruction
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_31203 x =>
    ⟨"31203",[SingleDecisionsLaw.singleArticle StateTrade.agreement_31203.rule .outCA_31203
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_32152 x =>
    ⟨"32152",[SingleDecisionsLaw.singleArticle StateTrade.coordinate_32152.rule .instruction
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_32203 x =>
    ⟨"32203",[SingleDecisionsLaw.singleArticle StateTrade.verify_32203.rule .instruction
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_32452_1 x =>
    ⟨"32452.1",[SingleDecisionsLaw.singleArticle StateTrade.volume_32452_1.rule .outCA_32452_1
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_32552 x =>
    ⟨"32552",[SingleDecisionsLaw.singleArticle StateTrade.willful_32552.rule .test
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩

def enactStateTradeRule := readPlan enactStateTradePlan
theorem enactStateTrade_cases (k : String) (x : EnactStateTradeInput) (v : Judgments EnactStateTradeValue) :
    resolve (enactStateTradeRule k) x = some v ↔ permits (enactStateTradeRule k) x v :=
  prescribed_effect _ _ _
end TaxLaw.SectionDecisionsLaw
