import TaxLaw.StatuteResult
import TaxLaw.CrossStateExempt
import TaxLaw.TravelUse

namespace TaxLaw.SectionDecisionsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)
open SectionRule (governed asserted)

inductive EnactShopsFromCA_6386Input where
  | readCA_6386 («sellerPermit» : Bool) («incorporatedIntoOutsideRealtyUnderContract» : Bool) («properWrittenProof» : Bool)
  | readCA_6387 («solelyOutside» : Bool) («qualifiedExportAgent» : Bool) («actuallyToPortOutsideContinentalUSBeforeUse» : Bool)
  | readCA_6405 («input» : TaxLaw.Shops.Entry × Nat)
  | readCA_6410 («input» : Bool × Bool)
  | readCA_6422_1 («unusedField1» : Bool) («permitIssuedAsPrescribed» : Bool) («violatedBoardRules» : Bool)
  deriving Repr, ToJson, FromJson

inductive EnactShopsFromCA_6386Value where
  | amountOrCount (value : SourceReading.Decision (Nat))
  | outCA_6422_1 (value : SourceReading.Decision (Bool × Bool))
  deriving Repr, ToJson, DecidableEq

def enactShopsFromCA_6386Plan : EnactShopsFromCA_6386Input → Plan EnactShopsFromCA_6386Value
  | .readCA_6386 x1 x2 x3 =>
    ⟨"6386",[SingleDecisionsLaw.singleArticle Shops.outOfStateJob.rule .amountOrCount
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) (x1,x2,x3))]⟩
  | .readCA_6387 x1 x2 x3 =>
    ⟨"6387",[SingleDecisionsLaw.singleArticle Shops.foreignPort.rule .amountOrCount
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) (x1,x2,x3))]⟩
  | .readCA_6405 x =>
    ⟨"6405",[SingleDecisionsLaw.singleArticle Shops.personalLimit.rule .amountOrCount
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_6410 x =>
    ⟨"6410",[SingleDecisionsLaw.singleArticle Shops.singleTrip.rule .amountOrCount
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_6422_1 x1 x2 x3 =>
    ⟨"6422.1",[SingleDecisionsLaw.singleArticle Shops.clearance.rule .outCA_6422_1
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) (x1,x2,x3))]⟩

def enactShopsFromCA_6386Rule := readPlan enactShopsFromCA_6386Plan
theorem enactShopsFromCA_6386_cases (k : String) (x : EnactShopsFromCA_6386Input) (v : Judgments EnactShopsFromCA_6386Value) :
    resolve (enactShopsFromCA_6386Rule k) x = some v ↔ permits (enactShopsFromCA_6386Rule k) x v :=
  prescribed_effect _ _ _
end TaxLaw.SectionDecisionsLaw
