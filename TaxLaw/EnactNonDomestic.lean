import TaxLaw.StatuteResult
import TaxLaw.ForeignCompany
import TaxLaw.InfrastructureReceipts
import TaxLaw.WaterServiceCapital

namespace TaxLaw.SectionDecisionsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)
open SectionRule (governed asserted)

inductive EnactNonDomesticInput where
  | readCA_24325 («input» : Nat × TaxLaw.Lender.Capital)
  deriving Repr, ToJson, FromJson

inductive EnactNonDomesticValue where
  | outCA_24325 (value : SourceReading.Decision (TaxLaw.Lender.Treatment))
  deriving Repr, ToJson, DecidableEq

def enactNonDomesticPlan : EnactNonDomesticInput → Plan EnactNonDomesticValue
  | .readCA_24325 x =>
    ⟨"24325",[SingleDecisionsLaw.singleArticle NonDomestic.capital.rule .outCA_24325
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩

def enactNonDomesticRule := readPlan enactNonDomesticPlan
theorem enactNonDomestic_cases (k : String) (x : EnactNonDomesticInput) (v : Judgments EnactNonDomesticValue) :
    resolve (enactNonDomesticRule k) x = some v ↔ permits (enactNonDomesticRule k) x v :=
  prescribed_effect _ _ _
end TaxLaw.SectionDecisionsLaw
