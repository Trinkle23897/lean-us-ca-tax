import TaxLaw.AnnualParcelRules
namespace TaxLaw.RealLawCases
open Lean

inductive Task where
  | passAndSell (facts : RealLaw.Passage)
  | sellAndMove (facts : RealLaw.Mover)
  | textReal (facts : RealLaw.Given)
  deriving Repr, ToJson, FromJson

inductive Answer where
  | passAndSell (r : RealLaw.Sold)
  | sellAndMove (r : RealLaw.ClosingReport)
  | textReal (r : RealLaw.Disposition)
  deriving Repr

instance : ToJson Answer where
  toJson
    | .passAndSell q => toJson q
    | .sellAndMove q => toJson q
    | .textReal q => toJson q

def run (ask : Task) : Except String Answer := do
  match ask with
  | .passAndSell x => return .passAndSell (← RealLaw.passAndSell x)
  | .sellAndMove x => return .sellAndMove (← RealLaw.sellAndMove x)
  | .textReal x => return .textReal (RealLaw.consequence x)
end TaxLaw.RealLawCases
