import TaxLaw.StatuteResult
import TaxLaw.FederalTrustReceipts
import TaxLaw.TaxCommittee

namespace TaxLaw.SectionDecisionsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)
open SectionRule (governed asserted)

inductive EnactAgencyFundsInput where
  | readUS_8001 («input» : Unit)
  | readUS_8003 («input» : Bool × Bool)
  | readUS_9500 («input» : Unit)
  | readUS_9601 («input» : Nat × Nat)
  deriving Repr, ToJson, FromJson

inductive EnactAgencyFundsValue where
  | instruction (value : SourceReading.Decision (String))
  | outUS_8003 (value : SourceReading.Decision (Bool × String))
  | outUS_9601 (value : SourceReading.Decision (String × Int))
  deriving Repr, ToJson, DecidableEq

def enactAgencyFundsPlan : EnactAgencyFundsInput → Plan EnactAgencyFundsValue
  | .readUS_8001 x =>
    ⟨"US:8001",[SingleDecisionsLaw.singleArticle AgencyFunds.created.rule .instruction
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readUS_8003 x =>
    ⟨"US:8003",[SingleDecisionsLaw.singleArticle AgencyFunds.elections.rule .outUS_8003
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readUS_9500 x =>
    ⟨"US:9500",[SingleDecisionsLaw.singleArticle AgencyFunds.trustCode.rule .instruction
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readUS_9601 x =>
    ⟨"US:9601",[SingleDecisionsLaw.singleArticle AgencyFunds.transfers.rule .outUS_9601
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩

def enactAgencyFundsRule := readPlan enactAgencyFundsPlan
theorem enactAgencyFunds_cases (k : String) (x : EnactAgencyFundsInput) (v : Judgments EnactAgencyFundsValue) :
    resolve (enactAgencyFundsRule k) x = some v ↔ permits (enactAgencyFundsRule k) x v :=
  prescribed_effect _ _ _
end TaxLaw.SectionDecisionsLaw
