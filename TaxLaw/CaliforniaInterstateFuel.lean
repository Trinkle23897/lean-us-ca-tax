import TaxLaw.FuelAnnualAdjustments
import TaxLaw.InterstateDieselAccounting
import TaxLaw.InterstateFuelDecals
namespace TaxLaw.StateProcedureLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

inductive StateFuelRatesQuestion where
  | ca7360 (facts : MainFuelLevy)
  | ca60050 (facts : MainFuelLevy)
  deriving Repr, ToJson, FromJson

def stateFuelRatesPlan : StateFuelRatesQuestion → Plan FuelEffect
  | .ca7360 x => primaryFuelRows "7360" x
  | .ca60050 x => primaryFuelRows "60050" x

abbrev stateFuelRatesRule := readPlan stateFuelRatesPlan
theorem stateFuelRates_cases (key : String) (x : StateFuelRatesQuestion) (v : Judgments FuelEffect) :
    resolve (stateFuelRatesRule key) x = some v ↔ permits (stateFuelRatesRule key) x v :=
  prescribed_effect _ _ _

inductive InterstateDieselAccountsQuestion where
  | ca60115 (facts : DieselAccount)
  | ca60202 (facts : DieselAccount)
  deriving Repr, ToJson, FromJson

def interstateDieselAccountsPlan : InterstateDieselAccountsQuestion → Plan FuelEffect
  | .ca60115 x => interstateDieselRows "60115" x
  | .ca60202 x => interstateDieselRows "60202" x

abbrev interstateDieselAccountsRule := readPlan interstateDieselAccountsPlan
theorem interstateDieselAccounts_cases (key : String) (x : InterstateDieselAccountsQuestion) (v : Judgments FuelEffect) :
    resolve (interstateDieselAccountsRule key) x = some v ↔ permits (interstateDieselAccountsRule key) x v :=
  prescribed_effect _ _ _

inductive DieselPriceSeriesQuestion where
  | ca60116 (facts : WeeklyDieselSurvey)
  deriving Repr, ToJson, FromJson

def dieselPriceSeriesPlan : DieselPriceSeriesQuestion → Plan FuelEffect
  | .ca60116 x => dieselSurveyRows "60116" x

abbrev dieselPriceSeriesRule := readPlan dieselPriceSeriesPlan
theorem dieselPriceSeries_cases (key : String) (x : DieselPriceSeriesQuestion) (v : Judgments FuelEffect) :
    resolve (dieselPriceSeriesRule key) x = some v ↔ permits (dieselPriceSeriesRule key) x v :=
  prescribed_effect _ _ _

inductive FuelFourDayEntryQuestion where
  | ca60122 (facts : TripEntry)
  | ca8708 (facts : TripEntry)
  deriving Repr, ToJson, FromJson

def fuelFourDayEntryPlan : FuelFourDayEntryQuestion → Plan FuelEffect
  | .ca60122 x => roadPassRows "60122" x
  | .ca8708 x => roadPassRows "8708" x

abbrev fuelFourDayEntryRule := readPlan fuelFourDayEntryPlan
theorem fuelFourDayEntry_cases (key : String) (x : FuelFourDayEntryQuestion) (v : Judgments FuelEffect) :
    resolve (fuelFourDayEntryRule key) x = some v ↔ permits (fuelFourDayEntryRule key) x v :=
  prescribed_effect _ _ _

inductive ReciprocalFuelAgreementsQuestion where
  | ca9401 (facts : FuelAgreement)
  deriving Repr, ToJson, FromJson

def reciprocalFuelAgreementsPlan : ReciprocalFuelAgreementsQuestion → Plan Effect
  | .ca9401 x => fuelAgreementRows "9401" x

abbrev reciprocalFuelAgreementsRule := readPlan reciprocalFuelAgreementsPlan
theorem reciprocalFuelAgreements_cases (key : String) (x : ReciprocalFuelAgreementsQuestion) (v : Judgments Effect) :
    resolve (reciprocalFuelAgreementsRule key) x = some v ↔ permits (reciprocalFuelAgreementsRule key) x v :=
  prescribed_effect _ _ _

inductive IftaFuelPowersQuestion where
  | ca9407 (facts : FuelPactAction)
  deriving Repr, ToJson, FromJson

def iftaFuelPowersPlan : IftaFuelPowersQuestion → Plan Effect
  | .ca9407 x => iftaPowersRows "9407" x

abbrev iftaFuelPowersRule := readPlan iftaFuelPowersPlan
theorem iftaFuelPowers_cases (key : String) (x : IftaFuelPowersQuestion) (v : Judgments Effect) :
    resolve (iftaFuelPowersRule key) x = some v ↔ permits (iftaFuelPowersRule key) x v :=
  prescribed_effect _ _ _

inductive IftaFuelDecalsQuestion where
  | ca9420 (facts : FuelDecals)
  deriving Repr, ToJson, FromJson

def iftaFuelDecalsPlan : IftaFuelDecalsQuestion → Plan Effect
  | .ca9420 x => fuelDecalsRows "9420" x

abbrev iftaFuelDecalsRule := readPlan iftaFuelDecalsPlan
theorem iftaFuelDecals_cases (key : String) (x : IftaFuelDecalsQuestion) (v : Judgments Effect) :
    resolve (iftaFuelDecalsRule key) x = some v ↔ permits (iftaFuelDecalsRule key) x v :=
  prescribed_effect _ _ _

inductive IftaInformationQuestion where
  | ca9430 (facts : FuelInformationRequest)
  deriving Repr, ToJson, FromJson

def iftaInformationPlan : IftaInformationQuestion → Plan Effect
  | .ca9430 x => sharePactRows "9430" x

abbrev iftaInformationRule := readPlan iftaInformationPlan
theorem iftaInformation_cases (key : String) (x : IftaInformationQuestion) (v : Judgments Effect) :
    resolve (iftaInformationRule key) x = some v ↔ permits (iftaInformationRule key) x v :=
  prescribed_effect _ _ _

end TaxLaw.StateProcedureLaw
