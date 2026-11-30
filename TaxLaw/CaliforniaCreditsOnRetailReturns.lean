import TaxLaw.FilmCreditAgainstRetailTax
namespace TaxLaw.StateProcedureLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

inductive MainStreetRetailElectionsQuestion where
  | ca6902x8 (facts : HiringRequest)
  | ca6902x10 (facts : HiringRequest)
  | ca6902x7 (facts : HiringReturn)
  | ca6902x9 (facts : HiringReturn)
  deriving Repr, ToJson, FromJson

def mainStreetRetailElectionsPlan : MainStreetRetailElectionsQuestion → Plan RegionalEffect
  | .ca6902x8 x => hiringRequestRows "6902.8" false x
  | .ca6902x10 x => hiringRequestRows "6902.10" true x
  | .ca6902x7 x => retailHiringRows "6902.7" false x
  | .ca6902x9 x => retailHiringRows "6902.9" true x

abbrev mainStreetRetailElectionsRule := readPlan mainStreetRetailElectionsPlan
theorem mainStreetRetailElections_cases (key : String) (x : MainStreetRetailElectionsQuestion) (v : Judgments RegionalEffect) :
    resolve (mainStreetRetailElectionsRule key) x = some v ↔ permits (mainStreetRetailElectionsRule key) x v :=
  prescribed_effect _ _ _

inductive StudioRetailElectionQuestion where
  | ca6902x5 (facts : FilmUseRequest)
  deriving Repr, ToJson, FromJson

def studioRetailElectionPlan : StudioRetailElectionQuestion → Plan RegionalEffect
  | .ca6902x5 x => movieRetailRows "6902.5" x

abbrev studioRetailElectionRule := readPlan studioRetailElectionPlan
theorem studioRetailElection_cases (key : String) (x : StudioRetailElectionQuestion) (v : Judgments RegionalEffect) :
    resolve (studioRetailElectionRule key) x = some v ↔ permits (studioRetailElectionRule key) x v :=
  prescribed_effect _ _ _

end TaxLaw.StateProcedureLaw
