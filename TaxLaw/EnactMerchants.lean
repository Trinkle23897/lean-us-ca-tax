import TaxLaw.StatuteResult
import TaxLaw.BulkPrepay
import TaxLaw.DealerPenalty
import TaxLaw.FuelPrepaymentAccounts
import TaxLaw.IndividualRules

namespace TaxLaw.SectionDecisionsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)
open SectionRule (governed asserted)

inductive EnactMerchantsInput where
  | readCA_6480_3 («input» : TaxLaw.Merchants.Dealer × TaxLaw.Date × Nat)
  | readCA_6592_5 («input» : Bool × Nat × List Nat)
  deriving Repr, ToJson, FromJson

inductive EnactMerchantsValue where
  | outCA_6480_3 (value : SourceReading.Decision (TaxLaw.Date × Nat))
  | outCA_6592_5 (value : SourceReading.Decision (Nat × Nat))
  deriving Repr, ToJson, DecidableEq

def enactMerchantsPlan : EnactMerchantsInput → Plan EnactMerchantsValue
  | .readCA_6480_3 x =>
    ⟨"6480.3",[SingleDecisionsLaw.singleArticle Merchants.fuelForm.rule .outCA_6480_3
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_6592_5 x =>
    ⟨"6592.5",[SingleDecisionsLaw.singleArticle Merchants.replaces.rule .outCA_6592_5
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩

def enactMerchantsRule := readPlan enactMerchantsPlan
theorem enactMerchants_cases (k : String) (x : EnactMerchantsInput) (v : Judgments EnactMerchantsValue) :
    resolve (enactMerchantsRule k) x = some v ↔ permits (enactMerchantsRule k) x v :=
  prescribed_effect _ _ _
end TaxLaw.SectionDecisionsLaw
