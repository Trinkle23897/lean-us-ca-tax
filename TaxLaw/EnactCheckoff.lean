import TaxLaw.StatuteResult
import TaxLaw.CampaignAccounts
import TaxLaw.PrimaryPayment

namespace TaxLaw.SectionDecisionsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)
open SectionRule (governed asserted)

inductive EnactCheckoffInput where
  | readUS_9001 («input» : Unit)
  | readUS_9031 («input» : Unit)
  deriving Repr, ToJson, FromJson

inductive EnactCheckoffValue where
  | instruction (value : SourceReading.Decision (String))
  deriving Repr, ToJson, DecidableEq

def enactCheckoffPlan : EnactCheckoffInput → Plan EnactCheckoffValue
  | .readUS_9001 x =>
    ⟨"US:9001",[SingleDecisionsLaw.singleArticle Checkoff.electionFundAct.rule .instruction
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readUS_9031 x =>
    ⟨"US:9031",[SingleDecisionsLaw.singleArticle Checkoff.primaryName.rule .instruction
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩

def enactCheckoffRule := readPlan enactCheckoffPlan
theorem enactCheckoff_cases (k : String) (x : EnactCheckoffInput) (v : Judgments EnactCheckoffValue) :
    resolve (enactCheckoffRule k) x = some v ↔ permits (enactCheckoffRule k) x v :=
  prescribed_effect _ _ _
end TaxLaw.SectionDecisionsLaw
