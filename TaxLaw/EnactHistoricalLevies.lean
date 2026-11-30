import TaxLaw.StatuteFormats
import TaxLaw.EvidenceUse
import TaxLaw.IndividualRules
import TaxLaw.QuarterReceipts

namespace TaxLaw.SectionDecisionsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)
open SectionRule (governed asserted)

inductive EnactHistoricalLeviesInput where
  | readCA_36006 («inScope» : Bool)
  | readCA_36011 («input» : TaxLaw.HistoricalLevies.Quarter)
  | readCA_36032 («input» : California.Date)
  | readCA_36033 («input» : California.Date)
  | readCA_36035 («inScope» : Bool)
  | readCA_36037 («input» : Bool × Bool × Nat × Bool)
  | readCA_36042 («inScope» : Bool)
  | readUS_5822 («inScope» : Bool)
  | readUS_5843 («inScope» : Bool)
  | readUS_5847 («inScope» : Bool)
  | readUS_5849 («inScope» : Bool)
  deriving Repr, ToJson, FromJson

inductive EnactHistoricalLeviesValue where
  | instruction (value : SourceReading.Decision (String))
  | outCA_36011 (value : SourceReading.Decision (Except String TaxLaw.HistoricalLevies.Taxes))
  | outCA_36032 (value : SourceReading.Decision (TaxLaw.Date))
  | outCA_36033 (value : SourceReading.Decision (TaxLaw.Date × String))
  | outCA_36037 (value : SourceReading.Decision (Bool × Bool))
  deriving Repr, ToJson, DecidableEq

def enactHistoricalLeviesPlan : EnactHistoricalLeviesInput → Plan EnactHistoricalLeviesValue
  | .readCA_36006 x =>
    ⟨"36006",[SingleDecisionsLaw.singleArticle HistoricalLevies.nameOfAct.rule .instruction
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_36011 x =>
    ⟨"36011",[SingleDecisionsLaw.singleArticle HistoricalLevies.quarterLevy.rule .outCA_36011
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_36032 x =>
    ⟨"36032",[SingleDecisionsLaw.singleArticle HistoricalLevies.quarterPayment.rule .outCA_36032
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_36033 x =>
    ⟨"36033",[SingleDecisionsLaw.singleArticle HistoricalLevies.quarterReturn.rule .outCA_36033
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_36035 x =>
    ⟨"36035",[SingleDecisionsLaw.singleArticle HistoricalLevies.freeInitial.rule .instruction
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_36037 x =>
    ⟨"36037",[SingleDecisionsLaw.singleArticle HistoricalLevies.mayRevoke.rule .outCA_36037
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_36042 x =>
    ⟨"36042",[SingleDecisionsLaw.singleArticle HistoricalLevies.notPreempted.rule .instruction
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readUS_5822 x =>
    ⟨"US:5822",[SingleDecisionsLaw.singleArticle HistoricalLevies.mandatoryRefusal.rule .instruction
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readUS_5843 x =>
    ⟨"US:5843",[SingleDecisionsLaw.singleArticle HistoricalLevies.returns.rule .instruction
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readUS_5847 x =>
    ⟨"US:5847",[SingleDecisionsLaw.singleArticle HistoricalLevies.independentBarrier.rule .instruction
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readUS_5849 x =>
    ⟨"US:5849",[SingleDecisionsLaw.singleArticle HistoricalLevies.reference.rule .instruction
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩

def enactHistoricalLeviesRule := readPlan enactHistoricalLeviesPlan
theorem enactHistoricalLevies_cases (k : String) (x : EnactHistoricalLeviesInput) (v : Judgments EnactHistoricalLeviesValue) :
    resolve (enactHistoricalLeviesRule k) x = some v ↔ permits (enactHistoricalLeviesRule k) x v :=
  prescribed_effect _ _ _
end TaxLaw.SectionDecisionsLaw
