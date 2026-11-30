import TaxLaw.SingleArticleOutcomes
import TaxLaw.DeathCollections
import TaxLaw.EstateExpense
import TaxLaw.Generations
import TaxLaw.IndividualRules
import TaxLaw.LegacyAssess
import TaxLaw.LegacyCourt
import TaxLaw.LegacyDebt
import TaxLaw.LegacyFiling
import TaxLaw.LegacyLien
import TaxLaw.LegacyRefund
import TaxLaw.TransferTax

namespace TaxLaw.SingleDecisionsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)
open SectionRule (governed asserted)

inductive SpecificEstateFromCA_16702Test where
  | byCA_16702 («facts» : TaxLaw.Legacy.HistoricalGST)
  | byCA_16731 («facts» : TaxLaw.Legacy.Inquiry)
  | byCA_16750 («facts» : TaxLaw.GST.Event)
  | byCA_16800 («facts» : TaxLaw.Legacy.Enforcement)
  | byCA_16810 («facts» : TaxLaw.Legacy.Enforcement)
  | byCA_16820 («facts» : TaxLaw.Legacy.Enforcement)
  | byCA_16830 («facts» : TaxLaw.Legacy.Enforcement)
  | byCA_16850 («facts» : TaxLaw.Legacy.ClaimDate)
  | byCA_16851 («facts» : TaxLaw.Legacy.ClaimDate)
  | byCA_16860 («facts» : TaxLaw.Legacy.ClaimDate)
  | byCA_16861 («facts» : TaxLaw.Legacy.ClaimDate)
  | byCA_16880 («facts» : TaxLaw.Legacy.Venue)
  | byCA_16881 («facts» : TaxLaw.Legacy.Venue)
  | byUS_2054 («facts» : TaxLaw.Succession.Loss)
  | byUS_2208 («facts» : TaxLaw.Succession.IslandCitizen)
  | byUS_2209 («facts» : TaxLaw.Succession.IslandCitizen)
  deriving Repr, ToJson, FromJson

inductive SpecificEstateFromCA_16702Result where
  | test (value : SourceReading.Decision (Bool))
  | amountOrCount (value : SourceReading.Decision (Nat))
  | resultCA_16750 (value : SourceReading.Decision (TaxLaw.GST.Payer))
  | instruction (value : SourceReading.Decision (String))
  | resultCA_16810 (value : SourceReading.Decision (TaxLaw.Legacy.Secured))
  | resultCA_16851 (value : SourceReading.Decision (TaxLaw.Date × Bool × Bool))
  | resultCA_16860 (value : SourceReading.Decision (TaxLaw.Date × Bool))
  | resultCA_16880 (value : SourceReading.Decision (Option Nat))
  | resultCA_16881 (value : SourceReading.Decision (List Nat × Bool))
  deriving Repr, ToJson, DecidableEq

def specificEstateFromCA_16702Plan : SpecificEstateFromCA_16702Test → Plan SpecificEstateFromCA_16702Result
  | .byCA_16702 x =>
    ⟨"16702",[singleArticle Legacy.transferBound.rule .test
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_16731 x =>
    ⟨"16731",[singleArticle Legacy.skipUnbounded.rule .amountOrCount
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_16750 x =>
    ⟨"16750",[singleArticle Legacy.gstPayer.rule .resultCA_16750
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_16800 x =>
    ⟨"16800",[singleArticle Legacy.enforceSkip.rule .instruction
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_16810 x =>
    ⟨"16810",[singleArticle Legacy.skippedProperty.rule .resultCA_16810
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_16820 x =>
    ⟨"16820",[singleArticle Legacy.bySkipWrit.rule .instruction
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_16830 x =>
    ⟨"16830",[singleArticle Legacy.skipLimit.rule .test
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_16850 x =>
    ⟨"16850",[singleArticle Legacy.skipRefund.rule .amountOrCount
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_16851 x =>
    ⟨"16851",[singleArticle Legacy.errorTime.rule .resultCA_16851
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_16860 x =>
    ⟨"16860",[singleArticle Legacy.reviewRefund.rule .resultCA_16860
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_16861 x =>
    ⟨"16861",[singleArticle Legacy.process.rule .instruction
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_16880 x =>
    ⟨"16880",[singleArticle Legacy.localCourt.rule .resultCA_16880
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_16881 x =>
    ⟨"16881",[singleArticle Legacy.outsideCourt.rule .resultCA_16881
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byUS_2054 x =>
    ⟨"US:2054",[singleArticle Succession.losses.rule .amountOrCount
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byUS_2208 x =>
    ⟨"US:2208",[singleArticle Succession.usDecedent.rule .test
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byUS_2209 x =>
    ⟨"US:2209",[singleArticle Succession.foreignDecedent.rule .test
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩

def specificEstateFromCA_16702Rule := readPlan specificEstateFromCA_16702Plan
theorem specificEstateFromCA_16702_cases (k : String) (x : SpecificEstateFromCA_16702Test) (v : Judgments SpecificEstateFromCA_16702Result) :
    resolve (specificEstateFromCA_16702Rule k) x = some v ↔ permits (specificEstateFromCA_16702Rule k) x v :=
  prescribed_effect _ _ _
end TaxLaw.SingleDecisionsLaw
