import TaxLaw.SingleArticleOutcomes
import TaxLaw.LaterOperators
import TaxLaw.PortAssessment
import TaxLaw.TankMaintenance

namespace TaxLaw.SingleDecisionsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)
open SectionRule (governed asserted)

inductive SpecificSurchargesTest where
  | byCA_44005 («facts» : TaxLaw.Environmental.PortCall)
  | byCA_55363 («willfulEvasionOrAttempt» : Bool)
  | byCA_50108_1 («facts» : TaxLaw.ResourceFee.Tank)
  deriving Repr, ToJson, FromJson

inductive SpecificSurchargesResult where
  | resultCA_44005 (value : SourceReading.Decision (California.Date))
  | resultCA_55363 (value : SourceReading.Decision (Option (Nat × List Nat)))
  | test (value : SourceReading.Decision (Bool))
  deriving Repr, ToJson, DecidableEq

def specificSurchargesPlan : SpecificSurchargesTest → Plan SpecificSurchargesResult
  | .byCA_44005 x =>
    ⟨"44005",[singleArticle Environmental.due_44005.rule .resultCA_44005
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_55363 x =>
    ⟨"55363",[singleArticle Environmental.intent_55363.rule .resultCA_55363
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_50108_1 x =>
    ⟨"50108.1",[singleArticle ResourceFee.enroll_50108_1.rule .test
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩

def specificSurchargesRule := readPlan specificSurchargesPlan
theorem specificSurcharges_cases (k : String) (x : SpecificSurchargesTest) (v : Judgments SpecificSurchargesResult) :
    resolve (specificSurchargesRule k) x = some v ↔ permits (specificSurchargesRule k) x v :=
  prescribed_effect _ _ _
end TaxLaw.SingleDecisionsLaw
