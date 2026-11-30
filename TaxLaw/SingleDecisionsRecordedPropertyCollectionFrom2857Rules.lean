import TaxLaw.RecordedPropertyCollectionFrom2857
import TaxLaw.RecordedPropertyCollectionFrom3104_5
import TaxLaw.RecordedTaxSale
import TaxLaw.RecordedTaxSaleFrom3792
import TaxLaw.SingleDecisionsRecordedPropertyCollectionFrom2857Texts
namespace TaxLaw.SingleDecisionsRecordedPropertyCollectionFrom2857Law
open Lean
open TaxLaw.SingleDecisionsLaw
open CodeConstructionLaw (Judgments)
set_option maxHeartbeats 6000000

inductive Question where
  | recordedPropertyCollectionFrom2857 (facts : RecordedPropertyCollectionFrom2857Question)
  | recordedPropertyCollectionFrom3104_5 (facts : RecordedPropertyCollectionFrom3104_5Question)
  | recordedTaxSale (facts : RecordedTaxSaleQuestion)
  | recordedTaxSaleFrom3792 (facts : RecordedTaxSaleFrom3792Question)
  deriving Repr, ToJson, FromJson

inductive Reply where
  | recordedPropertyCollectionFrom2857 (v : Judgments Finding)
  | recordedPropertyCollectionFrom3104_5 (v : Judgments Finding)
  | recordedTaxSale (v : Judgments Finding)
  | recordedTaxSaleFrom3792 (v : Judgments Finding)
  deriving Repr, ToJson, DecidableEq

def findRule (c : Code) : Question → ByText.Deduction Reply
  | .recordedPropertyCollectionFrom2857 x => ByText.fromRule .recordedPropertyCollectionFrom2857
      (ReturnsAndCollectionLaw.resolve (recordedPropertyCollectionFrom2857Rule c.label) x) _ (recordedPropertyCollectionFrom2857_cases c.label x)
  | .recordedPropertyCollectionFrom3104_5 x => ByText.fromRule .recordedPropertyCollectionFrom3104_5
      (ReturnsAndCollectionLaw.resolve (recordedPropertyCollectionFrom3104_5Rule c.label) x) _ (recordedPropertyCollectionFrom3104_5_cases c.label x)
  | .recordedTaxSale x => ByText.fromRule .recordedTaxSale
      (ReturnsAndCollectionLaw.resolve (recordedTaxSaleRule c.label) x) _ (recordedTaxSale_cases c.label x)
  | .recordedTaxSaleFrom3792 x => ByText.fromRule .recordedTaxSaleFrom3792
      (ReturnsAndCollectionLaw.resolve (recordedTaxSaleFrom3792Rule c.label) x) _ (recordedTaxSaleFrom3792_cases c.label x)

def library : ByText.Group Code Question Reply := ⟨Code.words,findRule⟩
abbrev Given := ByText.Input Code Question
abbrev Enrolled := library.Entry
abbrev program := library.program
abbrev consequence := library.apply
abbrev Disposition := SourceReading.Decision Reply

theorem on_text {p : Paragraphs.Page} (c : Enrolled p) (g : Option Bool) (q : Question) (v : Reply) :
    consequence ⟨c.rule,g,q⟩ = .effect v ↔
      g = some true ∧ p.body.map Prod.snd = c.rule.words ∧ (findRule c.rule q).permits v :=
  ByText.full_reading library c g q v
end TaxLaw.SingleDecisionsRecordedPropertyCollectionFrom2857Law
