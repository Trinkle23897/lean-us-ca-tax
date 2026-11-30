import TaxLaw.StatuteFormats
import TaxLaw.FamilyBenefits

namespace TaxLaw.SectionDecisionsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)
open SectionRule (governed asserted)

inductive EnactHealthPayInput where
  | readUS_139A («input» : TaxLaw.HealthPay.Payment × Nat)
  | readUS_139H («input» : TaxLaw.HealthPay.Payment × Nat)
  | readUS_139I («input» : TaxLaw.HealthPay.Payment × Nat)
  deriving Repr, ToJson, FromJson

inductive EnactHealthPayValue where
  | amountOrCount (value : SourceReading.Decision (Nat))
  deriving Repr, ToJson, DecidableEq

def enactHealthPayPlan : EnactHealthPayInput → Plan EnactHealthPayValue
  | .readUS_139A x =>
    ⟨"US:139A",[SingleDecisionsLaw.singleArticle HealthPay.subsidy.rule .amountOrCount
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readUS_139H x =>
    ⟨"US:139H",[SingleDecisionsLaw.singleArticle HealthPay.returnedInterest.rule .amountOrCount
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readUS_139I x =>
    ⟨"US:139I",[SingleDecisionsLaw.singleArticle HealthPay.premiumRelief.rule .amountOrCount
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩

def enactHealthPayRule := readPlan enactHealthPayPlan
theorem enactHealthPay_cases (k : String) (x : EnactHealthPayInput) (v : Judgments EnactHealthPayValue) :
    resolve (enactHealthPayRule k) x = some v ↔ permits (enactHealthPayRule k) x v :=
  prescribed_effect _ _ _
end TaxLaw.SectionDecisionsLaw
