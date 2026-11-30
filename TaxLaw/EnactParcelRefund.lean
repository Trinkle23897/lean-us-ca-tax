import TaxLaw.StatuteFormats
import TaxLaw.PropertyRefundSuit

namespace TaxLaw.SectionDecisionsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)
open SectionRule (governed asserted)

inductive EnactParcelRefundInput where
  | readCA_5140 («input» : TaxLaw.ParcelRefund.Suit)
  deriving Repr, ToJson, FromJson

inductive EnactParcelRefundValue where
  | outCA_5140 (value : SourceReading.Decision (Except String TaxLaw.ParcelRefund.ProcedureStatus))
  deriving Repr, ToJson, DecidableEq

def enactParcelRefundPlan : EnactParcelRefundInput → Plan EnactParcelRefundValue
  | .readCA_5140 x =>
    ⟨"5140",[SingleDecisionsLaw.singleArticle ParcelRefund.superiorOnly.rule .outCA_5140
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩

def enactParcelRefundRule := readPlan enactParcelRefundPlan
theorem enactParcelRefund_cases (k : String) (x : EnactParcelRefundInput) (v : Judgments EnactParcelRefundValue) :
    resolve (enactParcelRefundRule k) x = some v ↔ permits (enactParcelRefundRule k) x v :=
  prescribed_effect _ _ _
end TaxLaw.SectionDecisionsLaw
