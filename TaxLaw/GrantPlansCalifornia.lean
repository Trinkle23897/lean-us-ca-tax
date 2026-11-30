import TaxLaw.CaliforniaProgramGrants
import TaxLaw.GrantsAndRecoveries

namespace TaxLaw.CorporateEarningsLaw
open Lean (ToJson FromJson)
open CodeConstructionLaw (Plan Judgments readPlan)
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

inductive GrantsAndUtilityBills where
  | tax17158z2 (x : BusinessRelief)
  | tax24308z2 (x : BusinessRelief)
  | tax17158z3 (x : BusinessRelief)
  | tax24308z3 (x : BusinessRelief)
  | tax17131z8 (x : BusinessRelief)
  | tax24308z6 (x : BusinessRelief)
  | tax17131z16 (x : TaxLaw.Aid.Grant)
  | tax24308z4 (x : TaxLaw.Aid.Grant)
  | tax17131z17 (x : TaxLaw.Aid.Grant)
  | tax24308z5y2022320 (x : TaxLaw.Aid.Grant)
  | tax17131z20 (x : TaxLaw.Aid.Grant)
  | tax17138z2 (x : TaxLaw.Aid.Grant)
  | tax24308z9 (x : TaxLaw.Aid.Grant)
  | tax17158z1 (x : TaxLaw.Aid.Grant)
  | tax24311 (x : TaxLaw.Aid.Grant)
  | tax17158 (x : TaxLaw.Aid.Grant)
  | tax24312 (x : TaxLaw.Aid.Grant)
  | tax24310z5 (x : TaxLaw.Aid.Grant)
  | tax17138z1 (x : TaxLaw.ExclusionLaw.Effort)
  | tax24308z1 (x : TaxLaw.ExclusionLaw.Effort)
  | tax17138z3 (x : TaxLaw.ExclusionLaw.Mitigation)
  | tax24308z7 (x : TaxLaw.ExclusionLaw.Mitigation)
  | tax17135z5 (x : ForestryAward)
  | tax24308z5y1994223 (x : ForestryAward)
  | tax17136 (x : BoundaryPayment)
  | tax24308 (x : BoundaryPayment)
  | tax24326 (x : UtilitySubsidy)
  | tax17133z5 (x : BondTransferLanguage)
  | tax24314 (x : BondTransferLanguage)
  | tax24310 (x : TaxLaw.SALT.RecoveredItem)
  deriving Repr, FromJson, ToJson

def stateGrantSchedulesPlan : GrantsAndUtilityBills → Plan Effect
  | .tax17158z2 x => ⟨"17158.2",restaurantAidRows false x⟩
  | .tax24308z2 x => ⟨"24308.2",restaurantAidRows true x⟩
  | .tax17158z3 x => ⟨"17158.3",venueAidRows false x⟩
  | .tax24308z3 x => ⟨"24308.3",venueAidRows true x⟩
  | .tax17131z8 x => ⟨"17131.8",pandemicAidRows false x⟩
  | .tax24308z6 x => ⟨"24308.6",pandemicAidRows true x⟩
  | .tax17131z16 x => ⟨"17131.16",billPaymentRows false .waterArpa x⟩
  | .tax24308z4 x => ⟨"24308.4",billPaymentRows true .waterArpa x⟩
  | .tax17131z17 x => ⟨"17131.17",billPaymentRows false .arrearageArpa x⟩
  | .tax24308z5y2022320 x => ⟨"24308.5@RTC24308.5.2022320",billPaymentRows true .arrearageArpa x⟩
  | .tax17131z20 x => ⟨"17131.20",billPaymentRows false .arrearage2022 x⟩
  | .tax17138z2 x => ⟨"17138.2",groundsRebateRows false x⟩
  | .tax24308z9 x => ⟨"24308.9",groundsRebateRows true x⟩
  | .tax17158z1 x => ⟨"17158.1",companyMicroGrant false x⟩
  | .tax24311 x => ⟨"24311",companyMicroGrant true x⟩
  | .tax17158 x => ⟨"17158",separateSmallBusinessGrants false x⟩
  | .tax24312 x => ⟨"24312",separateSmallBusinessGrants true x⟩
  | .tax24310z5 x => ⟨"24310.5",applicableCreditPayment x⟩
  | .tax17138z1 x => ⟨"17138.1",powerIncentiveRows x⟩
  | .tax24308z1 x => ⟨"24308.1",powerIncentiveRows x⟩
  | .tax17138z3 x => ⟨"17138.3",seismicExclusionRows x⟩
  | .tax24308z7 x => ⟨"24308.7",seismicExclusionRows x⟩
  | .tax17135z5 x => ⟨"17135.5",forestryAwardRows x⟩
  | .tax24308z5y1994223 x => ⟨"24308.5@RTC24308.5.1994223",forestryAwardRows x⟩
  | .tax17136 x => ⟨"17136",forestTravelRows x⟩
  | .tax24308 x => ⟨"24308",forestTravelRows x⟩
  | .tax24326 x => ⟨"24326",utilitySubsidyRows x⟩
  | .tax17133z5 x => ⟨"17133.5",bondTransferRows x⟩
  | .tax24314 x => ⟨"24314",bondTransferRows x⟩
  | .tax24310 x => ⟨"24310",recoveredFirmCreditRows x⟩

abbrev stateGrantSchedulesRule := readPlan stateGrantSchedulesPlan
theorem stateGrantSchedules_cases (k : String) (q : GrantsAndUtilityBills) (v : Judgments Effect) :
    resolve (stateGrantSchedulesRule k) q = some v ↔ permits (stateGrantSchedulesRule k) q v :=
  prescribed_effect _ _ _
end TaxLaw.CorporateEarningsLaw
