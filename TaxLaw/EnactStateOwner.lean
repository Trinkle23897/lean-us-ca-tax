import TaxLaw.StatuteResult
import TaxLaw.Unincorporated

namespace TaxLaw.SectionDecisionsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)
open SectionRule (governed asserted)

inductive EnactStateOwnerInput where
  | readCA_17943 («input» : TaxLaw.StateOwner.Business × Bool)
  deriving Repr, ToJson, FromJson

inductive EnactStateOwnerValue where
  | amountOrCount (value : SourceReading.Decision (Nat))
  deriving Repr, ToJson, DecidableEq

def enactStateOwnerPlan : EnactStateOwnerInput → Plan EnactStateOwnerValue
  | .readCA_17943 x =>
    ⟨"17943",[SingleDecisionsLaw.singleArticle StateOwner.studyIrrelevant.rule .amountOrCount
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩

def enactStateOwnerRule := readPlan enactStateOwnerPlan
theorem enactStateOwner_cases (k : String) (x : EnactStateOwnerInput) (v : Judgments EnactStateOwnerValue) :
    resolve (enactStateOwnerRule k) x = some v ↔ permits (enactStateOwnerRule k) x v :=
  prescribed_effect _ _ _
end TaxLaw.SectionDecisionsLaw
