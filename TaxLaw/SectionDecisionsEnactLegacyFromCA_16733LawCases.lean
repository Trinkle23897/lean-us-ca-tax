import TaxLaw.SectionDecisionsEnactLegacyFromCA_16733Examples
namespace TaxLaw.SectionDecisionsEnactLegacyFromCA_16733LawCases
open Lean

inductive Task where
  | textSectionDecisionsEnactLegacyFromCA_16733 (facts : SectionDecisionsEnactLegacyFromCA_16733Law.Given)
  deriving Repr, ToJson, FromJson

inductive Answer where
  | textSectionDecisionsEnactLegacyFromCA_16733 (r : SectionDecisionsEnactLegacyFromCA_16733Law.Disposition)
  deriving Repr

instance : ToJson Answer where
  toJson
    | .textSectionDecisionsEnactLegacyFromCA_16733 q => toJson q

def run (ask : Task) : Except String Answer := do
  match ask with
  | .textSectionDecisionsEnactLegacyFromCA_16733 x => return .textSectionDecisionsEnactLegacyFromCA_16733 (SectionDecisionsEnactLegacyFromCA_16733Law.consequence x)
end TaxLaw.SectionDecisionsEnactLegacyFromCA_16733LawCases
