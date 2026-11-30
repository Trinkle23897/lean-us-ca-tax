import TaxLaw.DedicatedCityTaxes
import TaxLaw.CountyPublicPrograms
import TaxLaw.RegionalTransitAndHousing
import TaxLaw.SanDiegoFacilityTax
namespace TaxLaw.StateProcedureLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

inductive DedicatedCityLeviesQuestion where
  | ca7286x20 (facts : CityProposal)
  | ca7286x21 (facts : CityProposal)
  | ca7286x24 (facts : CityProposal)
  | ca7286x25 (facts : CityProposal)
  | ca7286x26 (facts : CityProposal)
  | ca7286x44 (facts : CityProposal)
  | ca7286x45 (facts : CityProposal)
  | ca7286x48 (facts : CityProposal)
  | ca7286x50 (facts : CityProposal)
  | ca7286x52 (facts : CityProposal)
  | ca7286x60 (facts : CityProposal)
  | ca7286x70 (facts : CityProposal)
  | ca7286x75 (facts : CityProposal)
  | ca7286x80 (facts : CityProposal)
  | ca7290 (facts : CityProposal)
  deriving Repr, ToJson, FromJson

def dedicatedCityLeviesPlan : DedicatedCityLeviesQuestion → Plan Effect
  | .ca7286x20 x => municipalRows "7286.20" .calexico x
  | .ca7286x21 x => municipalRows "7286.21" .calexico x
  | .ca7286x24 x => municipalRows "7286.24" .roads x
  | .ca7286x25 x => municipalRows "7286.25" .avalon x
  | .ca7286x26 x => municipalRows "7286.26" .avalon x
  | .ca7286x44 x => municipalRows "7286.44" .visalia x
  | .ca7286x45 x => municipalRows "7286.45" .clearlake x
  | .ca7286x48 x => municipalRows "7286.48" .clovis x
  | .ca7286x50 x => municipalRows "7286.50" .fortBragg x
  | .ca7286x52 x => municipalRows "7286.52" .woodland x
  | .ca7286x60 x => municipalRows "7286.60" .truckee x
  | .ca7286x70 x => municipalRows "7286.70" .placerville x
  | .ca7286x75 x => municipalRows "7286.75" .westSacramento x
  | .ca7286x80 x => municipalRows "7286.80" .sebastopol x
  | .ca7290 x => municipalRows "7290" .davis x

abbrev dedicatedCityLeviesRule := readPlan dedicatedCityLeviesPlan
theorem dedicatedCityLevies_cases (key : String) (x : DedicatedCityLeviesQuestion) (v : Judgments Effect) :
    resolve (dedicatedCityLeviesRule key) x = some v ↔ permits (dedicatedCityLeviesRule key) x v :=
  prescribed_effect _ _ _

inductive LocalCommunityPurposesQuestion where
  | ca7286x43 (facts : CommunityFunding)
  | ca7286x55 (facts : CommunityFunding)
  | ca7286x59 (facts : CommunityFunding)
  | ca7286x90 (facts : CommunityFunding)
  deriving Repr, ToJson, FromJson

def localCommunityPurposesPlan : LocalCommunityPurposesQuestion → Plan Effect
  | .ca7286x43 x => communityRows "7286.43" x
  | .ca7286x55 x => communityRows "7286.55" x
  | .ca7286x59 x => communityRows "7286.59" x
  | .ca7286x90 x => communityRows "7286.90" x

abbrev localCommunityPurposesRule := readPlan localCommunityPurposesPlan
theorem localCommunityPurposes_cases (key : String) (x : LocalCommunityPurposesQuestion) (v : Judgments Effect) :
    resolve (localCommunityPurposesRule key) x = some v ↔ permits (localCommunityPurposesRule key) x v :=
  prescribed_effect _ _ _

inductive SanDiegoJusticeQuestion where
  | ca7286x30 (facts : JusticeProposal)
  | ca7286x31 (facts : JusticeProposal)
  | ca7286x32 (facts : JusticeProposal)
  | ca7286x33 (facts : JusticeProposal)
  | ca7286x34 (facts : JusticeProposal)
  | ca7286x35 (facts : JusticeProposal)
  | ca7286x36 (facts : JusticeProposal)
  | ca7286x37 (facts : JusticeProposal)
  | ca7286x38 (facts : JusticeProposal)
  deriving Repr, ToJson, FromJson

def sanDiegoJusticePlan : SanDiegoJusticeQuestion → Plan Effect
  | .ca7286x30 x => justiceFacilityRows "7286.30" x
  | .ca7286x31 x => justiceFacilityRows "7286.31" x
  | .ca7286x32 x => justiceFacilityRows "7286.32" x
  | .ca7286x33 x => justiceFacilityRows "7286.33" x
  | .ca7286x34 x => justiceFacilityRows "7286.34" x
  | .ca7286x35 x => justiceFacilityRows "7286.35" x
  | .ca7286x36 x => justiceFacilityRows "7286.36" x
  | .ca7286x37 x => justiceFacilityRows "7286.37" x
  | .ca7286x38 x => justiceFacilityRows "7286.38" x

abbrev sanDiegoJusticeRule := readPlan sanDiegoJusticePlan
theorem sanDiegoJustice_cases (key : String) (x : SanDiegoJusticeQuestion) (v : Judgments Effect) :
    resolve (sanDiegoJusticeRule key) x = some v ↔ permits (sanDiegoJusticeRule key) x v :=
  prescribed_effect _ _ _

inductive RegionalTransitAndMeasureHQuestion where
  | ca7286x40 (facts : HousingMeasureH)
  | ca7286x65 (facts : PeninsulaRail)
  | ca7290x5 (facts : SolanoMeasure)
  deriving Repr, ToJson, FromJson

def regionalTransitAndMeasureHPlan : RegionalTransitAndMeasureHQuestion → Plan Effect
  | .ca7286x40 x => housingMeasureRows "7286.40" x
  | .ca7286x65 x => peninsulaRows "7286.65" x
  | .ca7290x5 x => solanoTransitRows "7290.5" x

abbrev regionalTransitAndMeasureHRule := readPlan regionalTransitAndMeasureHPlan
theorem regionalTransitAndMeasureH_cases (key : String) (x : RegionalTransitAndMeasureHQuestion) (v : Judgments Effect) :
    resolve (regionalTransitAndMeasureHRule key) x = some v ↔ permits (regionalTransitAndMeasureHRule key) x v :=
  prescribed_effect _ _ _

end TaxLaw.StateProcedureLaw
