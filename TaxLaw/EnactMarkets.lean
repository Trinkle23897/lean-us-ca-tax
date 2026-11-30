import TaxLaw.StatuteResult
import TaxLaw.TransferRights
import TaxLaw.TransfersOfInventions

namespace TaxLaw.SectionDecisionsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)
open SectionRule (governed asserted)

inductive EnactMarketsInput where
  | readUS_1241 («input» : TaxLaw.Markets.Termination × Nat)
  deriving Repr, ToJson, FromJson

inductive EnactMarketsValue where
  | amountOrCount (value : SourceReading.Decision (Nat))
  deriving Repr, ToJson, DecidableEq

def enactMarketsPlan : EnactMarketsInput → Plan EnactMarketsValue
  | .readUS_1241 x =>
    ⟨"US:1241",[SingleDecisionsLaw.singleArticle Markets.cancellation.rule .amountOrCount
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩

def enactMarketsRule := readPlan enactMarketsPlan
theorem enactMarkets_cases (k : String) (x : EnactMarketsInput) (v : Judgments EnactMarketsValue) :
    resolve (enactMarketsRule k) x = some v ↔ permits (enactMarketsRule k) x v :=
  prescribed_effect _ _ _
end TaxLaw.SectionDecisionsLaw
