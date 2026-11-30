import TaxLaw.StatuteResult
import TaxLaw.CharitableRemainder
import TaxLaw.TrustArrears
import TaxLaw.TrustReturn

namespace TaxLaw.SectionDecisionsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)
open SectionRule (governed asserted)

inductive EnactTrustIncomeInput where
  | readCA_17734 («input» : Int × Int)
  | readCA_17745_1 («year» : Nat)
  | readCA_17755 («input» : Nat × TaxLaw.TrustIncome.Remainder)
  deriving Repr, ToJson, FromJson

inductive EnactTrustIncomeValue where
  | signedAmountOrCount (value : SourceReading.Decision (Int))
  | test (value : SourceReading.Decision (Bool))
  | amountOrCount (value : SourceReading.Decision (Nat))
  deriving Repr, ToJson, DecidableEq

def enactTrustIncomePlan : EnactTrustIncomeInput → Plan EnactTrustIncomeValue
  | .readCA_17734 x =>
    ⟨"17734",[SingleDecisionsLaw.singleArticle TrustIncome.nonresident.rule .signedAmountOrCount
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_17745_1 x =>
    ⟨"17745.1",[SingleDecisionsLaw.singleArticle TrustIncome.adoption.rule .test
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_17755 x =>
    ⟨"17755",[SingleDecisionsLaw.singleArticle TrustIncome.crtTax.rule .amountOrCount
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩

def enactTrustIncomeRule := readPlan enactTrustIncomePlan
theorem enactTrustIncome_cases (k : String) (x : EnactTrustIncomeInput) (v : Judgments EnactTrustIncomeValue) :
    resolve (enactTrustIncomeRule k) x = some v ↔ permits (enactTrustIncomeRule k) x v :=
  prescribed_effect _ _ _
end TaxLaw.SectionDecisionsLaw
