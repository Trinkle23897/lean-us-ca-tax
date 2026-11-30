import TaxLaw.OptionalAgriculturalValues
import TaxLaw.AffordableGroundLeases
namespace TaxLaw.StateProcedureLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

inductive RegulatedLocalAssetsQuestion where
  | ca401x4 (facts : Homesite)
  | ca401x6 (facts : DeveloperCosts)
  | ca401x8 (facts : PipelineAggregation)
  | ca401x16 (facts : PercentGood)
  | ca401x20 (facts : StudiedFactor)
  deriving Repr, ToJson, FromJson

def regulatedLocalAssetsPlan : RegulatedLocalAssetsQuestion → Plan RegionalEffect
  | .ca401x4 x => homesiteRows "401.4" x
  | .ca401x6 x => developerRows "401.6" x
  | .ca401x8 x => countyConduitRows "401.8" x
  | .ca401x16 x => percentGoodRows "401.16" x
  | .ca401x20 x => industryStudyRows "401.20" x

abbrev regulatedLocalAssetsRule := readPlan regulatedLocalAssetsPlan
theorem regulatedLocalAssets_cases (key : String) (x : RegulatedLocalAssetsQuestion) (v : Judgments RegionalEffect) :
    resolve (regulatedLocalAssetsRule key) x = some v ↔ permits (regulatedLocalAssetsRule key) x v :=
  prescribed_effect _ _ _

inductive EvidenceOnGroundLeaseQuestion where
  | ca402x1 (facts : LandUseValue)
  deriving Repr, ToJson, FromJson

def evidenceOnGroundLeasePlan : EvidenceOnGroundLeaseQuestion → Plan RegionalEffect
  | .ca402x1 x => landRestrictionsRows "402.1" x

abbrev evidenceOnGroundLeaseRule := readPlan evidenceOnGroundLeasePlan
theorem evidenceOnGroundLease_cases (key : String) (x : EvidenceOnGroundLeaseQuestion) (v : Judgments RegionalEffect) :
    resolve (evidenceOnGroundLeaseRule key) x = some v ↔ permits (evidenceOnGroundLeaseRule key) x v :=
  prescribed_effect _ _ _

inductive AgriculturalInstrumentsQuestion where
  | ca421 (facts : OpenClassification)
  | ca422 (facts : OpenClassification)
  | ca421x5 (facts : OpenClassification)
  | ca422x7 (facts : UrbanLand)
  deriving Repr, ToJson, FromJson

def agriculturalInstrumentsPlan : AgriculturalInstrumentsQuestion → Plan RegionalEffect
  | .ca421 x => listedLandRows "421" x
  | .ca422 x => listedLandRows "422" x
  | .ca421x5 x => listedLandRows "421.5" x
  | .ca422x7 x => urbanLandRows "422.7" x

abbrev agriculturalInstrumentsRule := readPlan agriculturalInstrumentsPlan
theorem agriculturalInstruments_cases (key : String) (x : AgriculturalInstrumentsQuestion) (v : Judgments RegionalEffect) :
    resolve (agriculturalInstrumentsRule key) x = some v ↔ permits (agriculturalInstrumentsRule key) x v :=
  prescribed_effect _ _ _

inductive IncomeAndNonrenewalQuestion where
  | ca423 (facts : IncomeCapitalization)
  | ca439x2 (facts : IncomeCapitalization)
  | ca426 (facts : ExpiringProperty)
  | ca439x3 (facts : ExpiringProperty)
  deriving Repr, ToJson, FromJson

def incomeAndNonrenewalPlan : IncomeAndNonrenewalQuestion → Plan RegionalEffect
  | .ca423 x => incomeValuationRows "423" x
  | .ca439x2 x => incomeValuationRows "439.2" x
  | .ca426 x => endingContractRows "426" x
  | .ca439x3 x => endingContractRows "439.3" x

abbrev incomeAndNonrenewalRule := readPlan incomeAndNonrenewalPlan
theorem incomeAndNonrenewal_cases (key : String) (x : IncomeAndNonrenewalQuestion) (v : Judgments RegionalEffect) :
    resolve (incomeAndNonrenewalRule key) x = some v ↔ permits (incomeAndNonrenewalRule key) x v :=
  prescribed_effect _ _ _

inductive HabitatAndRangelandQuestion where
  | ca423x3 (facts : FarmOption)
  | ca423x7 (facts : WildlifeLand)
  | ca423x8 (facts : GovernmentHabitat)
  deriving Repr, ToJson, FromJson

def habitatAndRangelandPlan : HabitatAndRangelandQuestion → Plan RegionalEffect
  | .ca423x3 x => localFarmRows "423.3" x
  | .ca423x7 x => habitatComparableRows "423.7" x
  | .ca423x8 x => designatedHabitatRows "423.8" x

abbrev habitatAndRangelandRule := readPlan habitatAndRangelandPlan
theorem habitatAndRangeland_cases (key : String) (x : HabitatAndRangelandQuestion) (v : Judgments RegionalEffect) :
    resolve (habitatAndRangelandRule key) x = some v ↔ permits (habitatAndRangelandRule key) x v :=
  prescribed_effect _ _ _

inductive ProductiveTimberIncomeQuestion where
  | ca423x5 (facts : OpenTimber)
  deriving Repr, ToJson, FromJson

def productiveTimberIncomePlan : ProductiveTimberIncomeQuestion → Plan RegionalEffect
  | .ca423x5 x => timberRightsRows "423.5" x

abbrev productiveTimberIncomeRule := readPlan productiveTimberIncomePlan
theorem productiveTimberIncome_cases (key : String) (x : ProductiveTimberIncomeQuestion) (v : Judgments RegionalEffect) :
    resolve (productiveTimberIncomeRule key) x = some v ↔ permits (productiveTimberIncomeRule key) x v :=
  prescribed_effect _ _ _

inductive ProductionZoneValuationQuestion where
  | ca431 (facts : TimberClassification)
  | ca434x1 (facts : TimberClassification)
  | ca434x5 (facts : TimberSchedule)
  | ca435 (facts : TimberSchedule)
  | ca437 (facts : Bool × Nat × Nat × Nat)
  deriving Repr, ToJson, FromJson

def productionZoneValuationPlan : ProductionZoneValuationQuestion → Plan RegionalEffect
  | .ca431 x => timberDefinitionRows "431" x
  | .ca434x1 x => timberDefinitionRows "434.1" x
  | .ca434x5 x => siteValueRows "434.5" x
  | .ca435 x => siteValueRows "435" x
  | .ca437 x => timberDebtRows "437" x

abbrev productionZoneValuationRule := readPlan productionZoneValuationPlan
theorem productionZoneValuation_cases (key : String) (x : ProductionZoneValuationQuestion) (v : Judgments RegionalEffect) :
    resolve (productionZoneValuationRule key) x = some v ↔ permits (productionZoneValuationRule key) x v :=
  prescribed_effect _ _ _

end TaxLaw.StateProcedureLaw
