import TaxLaw.GoverningBothTaxes
namespace TaxLaw.ConstructionLawCases
open Lean

inductive Task where
  | olderGift (facts : ConstructionLaw.EarlierGift)
  | olderHabitat (facts : ConstructionLaw.Preserver)
  | interestPart (facts : ConstructionLaw.AllocatedShare)
  | threePart (facts : ConstructionLaw.Trading)
  | textConstruction (facts : ConstructionLaw.Given)
  deriving Repr, ToJson, FromJson

inductive Answer where
  | olderGift (r : ConstructionLaw.WagesCarry)
  | olderHabitat (r : ConstructionLaw.LandReturn)
  | interestPart (r : ConstructionLaw.PaidOnShare)
  | threePart (r : ConstructionLaw.AcrossBooks)
  | textConstruction (r : ConstructionLaw.Disposition)
  deriving Repr

instance : ToJson Answer where
  toJson
    | .olderGift q => toJson q
    | .olderHabitat q => toJson q
    | .interestPart q => toJson q
    | .threePart q => toJson q
    | .textConstruction q => toJson q

def run (ask : Task) : Except String Answer := do
  match ask with
  | .olderGift x => return .olderGift (← ConstructionLaw.ownerCarry x)
  | .olderHabitat x => return .olderHabitat (← ConstructionLaw.companyGift x)
  | .interestPart x => return .interestPart (← ConstructionLaw.filePartner x)
  | .threePart x => return .threePart (← ConstructionLaw.compareFirm x)
  | .textConstruction x => return .textConstruction (ConstructionLaw.consequence x)
end TaxLaw.ConstructionLawCases
