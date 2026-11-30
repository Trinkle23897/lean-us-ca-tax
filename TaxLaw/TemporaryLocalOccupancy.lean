import TaxLaw.LocalAccommodationLevy

namespace TaxLaw.IncomeDeductionsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

inductive TemporaryLocalOccupancyFacts where
  | secCA_7280_RTC7280_20049361_5 (facts : RoomBooking)
  | secCA_7281_RTC7281_19711 (facts : RoomBooking)
  | secCA_7280_5_RTC7280_5_19876653 (facts : PledgedOccupancy)
  | secCA_7283_5_RTC7283_5_20049362 (facts : Levy.HotelSale)
  deriving Repr, ToJson, FromJson

def roomsTaxPlan : TemporaryLocalOccupancyFacts → Plan Effect
  | .secCA_7280_RTC7280_20049361_5 x => ⟨"CA:7280@RTC7280.20049361.5",RoomBooking.rows x⟩
  | .secCA_7281_RTC7281_19711 x => ⟨"CA:7281@RTC7281.19711",RoomBooking.mobileRows x⟩
  | .secCA_7280_5_RTC7280_5_19876653 x => ⟨"CA:7280.5@RTC7280.5.19876653",PledgedOccupancy.rows x⟩
  | .secCA_7283_5_RTC7283_5_20049362 x => ⟨"CA:7283.5@RTC7283.5.20049362",saleCollectionLines x⟩

def roomsTaxRule := readPlan roomsTaxPlan
theorem roomsTax_cases (k : String) (x : TemporaryLocalOccupancyFacts) (v : Judgments Effect) :
    resolve (roomsTaxRule k) x = some v ↔ permits (roomsTaxRule k) x v :=
  prescribed_effect _ _ _

end TaxLaw.IncomeDeductionsLaw
