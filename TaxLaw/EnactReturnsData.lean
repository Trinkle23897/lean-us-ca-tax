import TaxLaw.StatuteResult
import TaxLaw.SignsAndPlace
import TaxLaw.TrustRecipients

namespace TaxLaw.SectionDecisionsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)
open SectionRule (governed asserted)

inductive EnactReturnsDataInput where
  | readUS_6021 («taxableArticle» : Bool) («localOwnerPossessionCareOrControl» : Bool) («requiredListTransmitted» : Bool)
  | readUS_6036 («specifiedReceiverTrusteeAssigneeExecutor» : Bool) («regulatoryRelief» : Bool)
  deriving Repr, ToJson, FromJson

inductive EnactReturnsDataValue where
  | instruction (value : SourceReading.Decision (String))
  deriving Repr, ToJson, DecidableEq

def enactReturnsDataPlan : EnactReturnsDataInput → Plan EnactReturnsDataValue
  | .readUS_6021 x1 x2 x3 =>
    ⟨"US:6021",[SingleDecisionsLaw.singleArticle ReturnsData.ownerUnknown.rule .instruction
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) (x1,x2,x3))]⟩
  | .readUS_6036 x1 x2 =>
    ⟨"US:6036",[SingleDecisionsLaw.singleArticle ReturnsData.fiduciaryOfficer.rule .instruction
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) (x1,x2))]⟩

def enactReturnsDataRule := readPlan enactReturnsDataPlan
theorem enactReturnsData_cases (k : String) (x : EnactReturnsDataInput) (v : Judgments EnactReturnsDataValue) :
    resolve (enactReturnsDataRule k) x = some v ↔ permits (enactReturnsDataRule k) x v :=
  prescribed_effect _ _ _
end TaxLaw.SectionDecisionsLaw
