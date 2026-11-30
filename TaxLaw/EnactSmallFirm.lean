import TaxLaw.StatuteResult
import TaxLaw.FiscalTransition
import TaxLaw.ShareholderBasis
import TaxLaw.SmallCorporation

namespace TaxLaw.SectionDecisionsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)
open SectionRule (governed asserted)

inductive EnactSmallFirmInput where
  | readCA_23561 («input» : Bool × Bool)
  | readCA_23804 («input» : Nat × Nat × Nat)
  | readCA_23807 («input» : Nat × Nat)
  | readCA_24612 («input» : String)
  deriving Repr, ToJson, FromJson

inductive EnactSmallFirmValue where
  | instruction (value : SourceReading.Decision (String))
  | amountOrCount (value : SourceReading.Decision (Nat))
  | test (value : SourceReading.Decision (Bool))
  deriving Repr, ToJson, DecidableEq

def enactSmallFirmPlan : EnactSmallFirmInput → Plan EnactSmallFirmValue
  | .readCA_23561 x =>
    ⟨"23561",[SingleDecisionsLaw.singleArticle SmallFirm.terminationBlocked.rule .instruction
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_23804 x =>
    ⟨"23804",[SingleDecisionsLaw.singleArticle SmallFirm.inherited.rule .amountOrCount
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_23807 x =>
    ⟨"23807",[SingleDecisionsLaw.singleArticle SmallFirm.partnersHere.rule .test
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_24612 x =>
    ⟨"24612",[SingleDecisionsLaw.singleArticle SmallFirm.extraFundingTax.rule .test
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩

def enactSmallFirmRule := readPlan enactSmallFirmPlan
theorem enactSmallFirm_cases (k : String) (x : EnactSmallFirmInput) (v : Judgments EnactSmallFirmValue) :
    resolve (enactSmallFirmRule k) x = some v ↔ permits (enactSmallFirmRule k) x v :=
  prescribed_effect _ _ _
end TaxLaw.SectionDecisionsLaw
