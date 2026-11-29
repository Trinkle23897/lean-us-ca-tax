import TaxLaw.LocalAppraiser
namespace TaxLaw.CountyMarketCases
open Lean

inductive Task where
  | pipeline (facts : CountyMarket.Segment)
  | saleExample (facts : CountyMarket.Rent)
  | assessorDisclosure (facts : CountyMarket.Request)
  | rollRemedy (facts : CountyMarket.Roll)
  | neighbors (facts : CountyMarket.Joined)
  deriving Repr, ToJson, FromJson

inductive Answer where
  | pipeline (r : CountyMarket.Method)
  | saleExample (r : CountyMarket.EvidenceUse)
  | assessorDisclosure (r : CountyMarket.Terms)
  | rollRemedy (r : CountyMarket.Appeal)
  | neighbors (r : CountyMarket.Permission)
  deriving Repr

instance : ToJson Answer where
  toJson
    | .pipeline q => toJson q
    | .saleExample q => toJson q
    | .assessorDisclosure q => toJson q
    | .rollRemedy q => toJson q
    | .neighbors q => toJson q

def run (ask : Task) : Except String Answer := do
  match ask with
  | .pipeline x => return .pipeline (← CountyMarket.evalSegment x)
  | .saleExample x => return .saleExample (← CountyMarket.costEvidence x)
  | .assessorDisclosure x => return .assessorDisclosure (CountyMarket.disclose x)
  | .rollRemedy x => return .rollRemedy (CountyMarket.appeal x)
  | .neighbors x => return .neighbors (CountyMarket.combination x)
end TaxLaw.CountyMarketCases
