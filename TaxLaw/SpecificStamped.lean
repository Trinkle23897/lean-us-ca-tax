import TaxLaw.SingleArticleOutcomes
import TaxLaw.BondWithdrawals
import TaxLaw.DrawbackClaims
import TaxLaw.NicotineSale
import TaxLaw.RecoveredDistribution
import TaxLaw.RollTaxes

namespace TaxLaw.SingleDecisionsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)
open SectionRule (governed asserted)

inductive SpecificStampedTest where
  | byUS_5275 («facts» : TaxLaw.AlcoholLaw.Withdrawal)
  | byUS_5111 («facts» : TaxLaw.DrinkTaxes.Drawback)
  | byCA_30176_2 («facts» : TaxLaw.Stamped.Claim)
  | byCA_30178_2 («facts» : TaxLaw.Stamped.Claim)
  | byCA_30003 («facts» : TaxLaw.TobaccoLaw.Roll)
  | byCA_30101 («facts» : TaxLaw.TobaccoLaw.Lot)
  | byCA_31003 («facts» : TaxLaw.TobaccoLaw.Checkout)
  deriving Repr, ToJson, FromJson

inductive SpecificStampedResult where
  | instruction (value : SourceReading.Decision (String))
  | test (value : SourceReading.Decision (Bool))
  | resultCA_30176_2 (value : SourceReading.Decision (TaxLaw.Stamped.Allowance))
  | amountOrCount (value : SourceReading.Decision (Nat))
  deriving Repr, ToJson, DecidableEq

def specificStampedPlan : SpecificStampedTest → Plan SpecificStampedResult
  | .byUS_5275 x =>
    ⟨"US:5275",[singleArticle AlcoholLaw.userRecords.rule .instruction
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byUS_5111 x =>
    ⟨"US:5111",[singleArticle DrinkTaxes.eligible.rule .test
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_30176_2 x =>
    ⟨"30176.2",[singleArticle Stamped.restocked_30176_2.rule .resultCA_30176_2
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_30178_2 x =>
    ⟨"30178.2",[singleArticle Stamped.divided_30178_2.rule .resultCA_30176_2
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_30003 x =>
    ⟨"30003",[singleArticle TobaccoLaw.caDefined.rule .test
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_30101 x =>
    ⟨"30101",[singleArticle TobaccoLaw.baseTax.rule .amountOrCount
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_31003 x =>
    ⟨"31003",[singleArticle TobaccoLaw.receipt.rule .instruction
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩

def specificStampedRule := readPlan specificStampedPlan
theorem specificStamped_cases (k : String) (x : SpecificStampedTest) (v : Judgments SpecificStampedResult) :
    resolve (specificStampedRule k) x = some v ↔ permits (specificStampedRule k) x v :=
  prescribed_effect _ _ _
end TaxLaw.SingleDecisionsLaw
