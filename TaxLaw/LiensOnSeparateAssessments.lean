import TaxLaw.SecurityOnRelatedLand
namespace TaxLaw.StateProcedureLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

inductive CumulativeParcelRollsQuestion where
  | ca2152 (facts : List LevyItem × Bool)
  | ca2188x2 (facts : LeasedPortion)
  | ca2188x4 (facts : LeasedPortion)
  | ca2188x5 (facts : DevelopmentShare)
  | ca2188x6 (facts : DevelopmentShare)
  | ca2188x7 (facts : HousingProject)
  | ca2188x8 (facts : HousingProject)
  | ca2188x9 (facts : HousingProject)
  | ca2188x10 (facts : HousingProject)
  deriving Repr, ToJson, FromJson

def cumulativeParcelRollsPlan : CumulativeParcelRollsQuestion → Plan RegionalEffect
  | .ca2152 x => rollExtensionRows "2152" x
  | .ca2188x2 x => leaseAssessmentRows "2188.2" x
  | .ca2188x4 x => leaseAssessmentRows "2188.4" x
  | .ca2188x5 x => developmentRows "2188.5" x
  | .ca2188x6 x => developmentRows "2188.6" x
  | .ca2188x7 x => housingProjectRows "2188.7" x
  | .ca2188x8 x => housingProjectRows "2188.8" x
  | .ca2188x9 x => housingProjectRows "2188.9" x
  | .ca2188x10 x => housingProjectRows "2188.10" x

abbrev cumulativeParcelRollsRule := readPlan cumulativeParcelRollsPlan
theorem cumulativeParcelRolls_cases (key : String) (x : CumulativeParcelRollsQuestion) (v : Judgments RegionalEffect) :
    resolve (cumulativeParcelRollsRule key) x = some v ↔ permits (cumulativeParcelRollsRule key) x v :=
  prescribed_effect _ _ _

inductive RelatedLandLiensQuestion where
  | ca2189 (facts : RelatedRealty)
  | ca2189x3 (facts : RelatedRealty)
  | ca2189x7 (facts : RelatedRealty)
  | ca2189x5 (facts : RelatedRealty)
  | ca2189x6 (facts : RelatedRealty)
  | ca2190 (facts : RelatedRealty)
  | ca2191x3 (facts : RecorderLien)
  | ca2191x4 (facts : RecorderLien)
  | ca2194 (facts : RecorderLien)
  | ca2196 (facts : RecorderLien)
  | ca2191x6 (facts : RecorderLien)
  deriving Repr, ToJson, FromJson

def relatedLandLiensPlan : RelatedLandLiensQuestion → Plan RegionalEffect
  | .ca2189 x => relatedRealtyRows "2189" x
  | .ca2189x3 x => relatedRealtyRows "2189.3" x
  | .ca2189x7 x => relatedRealtyRows "2189.7" x
  | .ca2189x5 x => relatedRealtyRows "2189.5" x
  | .ca2189x6 x => relatedRealtyRows "2189.6" x
  | .ca2190 x => relatedRealtyRows "2190" x
  | .ca2191x3 x => recorderRows "2191.3" x
  | .ca2191x4 x => recorderRows "2191.4" x
  | .ca2194 x => recorderRows "2194" x
  | .ca2196 x => recorderRows "2196" x
  | .ca2191x6 x => recorderRows "2191.6" x

abbrev relatedLandLiensRule := readPlan relatedLandLiensPlan
theorem relatedLandLiens_cases (key : String) (x : RelatedLandLiensQuestion) (v : Judgments RegionalEffect) :
    resolve (relatedLandLiensRule key) x = some v ↔ permits (relatedLandLiensRule key) x v :=
  prescribed_effect _ _ _

end TaxLaw.StateProcedureLaw
