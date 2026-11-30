import TaxLaw.StatuteFormats
import TaxLaw.EstateAdministration
import TaxLaw.Generations
import TaxLaw.IndividualRules
import TaxLaw.InterestOnTax
import TaxLaw.LegacyAssess
import TaxLaw.LegacyCourt
import TaxLaw.LegacyDebt
import TaxLaw.LegacyFiling
import TaxLaw.LegacyLien
import TaxLaw.LegacyRefund
import TaxLaw.ProportionalTrustYears

namespace TaxLaw.SectionDecisionsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)
open SectionRule (governed asserted)

inductive EnactLegacyFromCA_16733Input where
  | readCA_16733 («input» : TaxLaw.Legacy.Inquiry × Nat × Nat)
  | readCA_16734 («input» : TaxLaw.Legacy.Correction)
  | readCA_16751 («input» : TaxLaw.GST.Event × TaxLaw.Date)
  | readCA_16752 («input» : TaxLaw.Legacy.Return × Nat)
  | readCA_16760 («input» : Nat × List TaxLaw.Reciprocal.Span)
  | readCA_16761 («input» : Nat × Nat × Nat × Nat)
  | readCA_16821 («input» : Bool × Bool × Bool)
  | readCA_16852 («unusedField1» : TaxLaw.Legacy.Standing) («final» : TaxLaw.Date) («excess» : Nat)
  | readCA_16862 («input» : TaxLaw.Legacy.ClaimDate × Bool)
  | readCA_16870 («input» : Nat × List TaxLaw.Reciprocal.Span)
  | readCA_16890 («input» : TaxLaw.Legacy.CivilMatter × Bool × Bool)
  | readCA_16903 («input» : Bool × Bool)
  | readCA_16904 («input» : Bool × Bool)
  | readCA_16911 («input» : TaxLaw.Legacy.Secret)
  deriving Repr, ToJson, FromJson

inductive EnactLegacyFromCA_16733Value where
  | outCA_16733 (value : SourceReading.Decision (String × String × Nat × Nat))
  | instruction (value : SourceReading.Decision (String))
  | outCA_16751 (value : SourceReading.Decision (TaxLaw.Date))
  | amountOrCount (value : SourceReading.Decision (Nat))
  | outCA_16761 (value : SourceReading.Decision (TaxLaw.Legacy.Posted))
  | test (value : SourceReading.Decision (Bool))
  | outCA_16852 (value : SourceReading.Decision (TaxLaw.Date × Nat))
  | outCA_16903 (value : SourceReading.Decision (String × String))
  deriving Repr, ToJson, DecidableEq

def enactLegacyFromCA_16733Plan : EnactLegacyFromCA_16733Input → Plan EnactLegacyFromCA_16733Value
  | .readCA_16733 x =>
    ⟨"16733",[SingleDecisionsLaw.singleArticle Legacy.sendToGST.rule .outCA_16733
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_16734 x =>
    ⟨"16734",[SingleDecisionsLaw.singleArticle Legacy.gstAction.rule .instruction
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_16751 x =>
    ⟨"16751",[SingleDecisionsLaw.singleArticle Legacy.whenSkipped.rule .outCA_16751
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_16752 x =>
    ⟨"16752",[SingleDecisionsLaw.singleArticle Legacy.skipDelinquent.rule .outCA_16751
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_16760 x =>
    ⟨"16760",[SingleDecisionsLaw.singleArticle Legacy.interestOnTransfer.rule .amountOrCount
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_16761 x =>
    ⟨"16761",[SingleDecisionsLaw.singleArticle Legacy.twoAmounts.rule .outCA_16761
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_16821 x =>
    ⟨"16821",[SingleDecisionsLaw.singleArticle Legacy.transferReached.rule .test
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_16852 x1 x2 x3 =>
    ⟨"16852",[SingleDecisionsLaw.singleArticle Legacy.afterJudgment.rule .outCA_16852
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) (x1,x2,x3))]⟩
  | .readCA_16862 x =>
    ⟨"16862",[SingleDecisionsLaw.singleArticle Legacy.decision.rule .instruction
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_16870 x =>
    ⟨"16870",[SingleDecisionsLaw.singleArticle Legacy.overGST.rule .amountOrCount
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_16890 x =>
    ⟨"16890",[SingleDecisionsLaw.singleArticle Legacy.skipProcedure.rule .instruction
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_16903 x =>
    ⟨"16903",[SingleDecisionsLaw.singleArticle Legacy.incomeAgency.rule .outCA_16903
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_16904 x =>
    ⟨"16904",[SingleDecisionsLaw.singleArticle Legacy.equalization.rule .outCA_16903
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_16911 x =>
    ⟨"16911",[SingleDecisionsLaw.singleArticle Legacy.allowSkip.rule .test
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩

def enactLegacyFromCA_16733Rule := readPlan enactLegacyFromCA_16733Plan
theorem enactLegacyFromCA_16733_cases (k : String) (x : EnactLegacyFromCA_16733Input) (v : Judgments EnactLegacyFromCA_16733Value) :
    resolve (enactLegacyFromCA_16733Rule k) x = some v ↔ permits (enactLegacyFromCA_16733Rule k) x v :=
  prescribed_effect _ _ _
end TaxLaw.SectionDecisionsLaw
