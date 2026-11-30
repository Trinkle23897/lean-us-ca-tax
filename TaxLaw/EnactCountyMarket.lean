import TaxLaw.StatuteResult
import TaxLaw.PipeROW

namespace TaxLaw.SectionDecisionsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)
open SectionRule (governed asserted)

inductive EnactCountyMarketInput where
  | readCA_401_13 («input» : Nat × List (Nat × Nat))
  deriving Repr, ToJson, FromJson

inductive EnactCountyMarketValue where
  | outCA_401_13 (value : SourceReading.Decision (Option (Nat × List Nat)))
  deriving Repr, ToJson, DecidableEq

def enactCountyMarketPlan : EnactCountyMarketInput → Plan EnactCountyMarketValue
  | .readCA_401_13 x =>
    ⟨"401.13",[SingleDecisionsLaw.singleArticle CountyMarket.whollyLocal.rule .outCA_401_13
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩

def enactCountyMarketRule := readPlan enactCountyMarketPlan
theorem enactCountyMarket_cases (k : String) (x : EnactCountyMarketInput) (v : Judgments EnactCountyMarketValue) :
    resolve (enactCountyMarketRule k) x = some v ↔ permits (enactCountyMarketRule k) x v :=
  prescribed_effect _ _ _
end TaxLaw.SectionDecisionsLaw
