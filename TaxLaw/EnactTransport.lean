import TaxLaw.StatuteResult
import TaxLaw.Transport

namespace TaxLaw.SectionDecisionsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)
open SectionRule (governed asserted)

inductive EnactTransportInput where
  | readCA_6272 («vehicle670AndIdentifiedOHV» : Bool × Bool)
  | readCA_6281 («input» : TaxLaw.Transport.Asset × TaxLaw.Transport.Transfer)
  deriving Repr, ToJson, FromJson

inductive EnactTransportValue where
  | test (value : SourceReading.Decision (Bool))
  deriving Repr, ToJson, DecidableEq

def enactTransportPlan : EnactTransportInput → Plan EnactTransportValue
  | .readCA_6272 x =>
    ⟨"6272",[SingleDecisionsLaw.singleArticle Transport.vehicle.rule .test
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_6281 x =>
    ⟨"6281",[SingleDecisionsLaw.singleArticle Transport.businessRule.rule .test
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩

def enactTransportRule := readPlan enactTransportPlan
theorem enactTransport_cases (k : String) (x : EnactTransportInput) (v : Judgments EnactTransportValue) :
    resolve (enactTransportRule k) x = some v ↔ permits (enactTransportRule k) x v :=
  prescribed_effect _ _ _
end TaxLaw.SectionDecisionsLaw
