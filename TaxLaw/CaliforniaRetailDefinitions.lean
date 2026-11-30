import TaxLaw.CharacterOfRetailTransfers
namespace TaxLaw.StateProcedureLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

inductive OrdinaryAndDigitalSaleQuestion where
  | ca6006v19879153 (facts : GoodsLaw.Access)
  | ca6006v2026232 (facts : GoodsLaw.Access)
  | ca6010v19879154 (facts : GoodsLaw.Access)
  | ca6010v2026235 (facts : GoodsLaw.Access)
  | ca6009v2026233 (facts : GoodsLaw.Access)
  | ca6016v2026239 (facts : GoodsLaw.Access)
  | ca6010x9v198212742 (facts : SoftwareFacts)
  | ca6010x9v2026238 (facts : SoftwareFacts)
  | ca6016x1 (facts : SoftwareFacts)
  | ca6016x2 (facts : SoftwareFacts)
  deriving Repr, ToJson, FromJson

def ordinaryAndDigitalSalePlan : OrdinaryAndDigitalSaleQuestion → Plan RegionalEffect
  | .ca6006v19879153 x => movementRows "CA:6006@RTC6006.19879153" false false x
  | .ca6006v2026232 x => movementRows "CA:6006@RTC6006.2026232" false true x
  | .ca6010v19879154 x => movementRows "CA:6010@RTC6010.19879154" true false x
  | .ca6010v2026235 x => movementRows "CA:6010@RTC6010.2026235" true true x
  | .ca6009v2026233 x => deviceOrSoftwareRows "CA:6009@RTC6009.2026233" true x
  | .ca6016v2026239 x => deviceOrSoftwareRows "CA:6016@RTC6016.2026239" false x
  | .ca6010x9v198212742 x => customProgramRows "CA:6010.9@RTC6010.9.198212742" false x
  | .ca6010x9v2026238 x => customProgramRows "CA:6010.9@RTC6010.9.2026238" true x
  | .ca6016x1 x => softwareContentRows "6016.1" x
  | .ca6016x2 x => softwareContentRows "6016.2" x

abbrev ordinaryAndDigitalSaleRule := readPlan ordinaryAndDigitalSalePlan
theorem ordinaryAndDigitalSale_cases (key : String) (x : OrdinaryAndDigitalSaleQuestion) (v : Judgments RegionalEffect) :
    resolve (ordinaryAndDigitalSaleRule key) x = some v ↔ permits (ordinaryAndDigitalSaleRule key) x v :=
  prescribed_effect _ _ _

inductive RetailCapacityAndCounterfeitQuestion where
  | ca6006x5 (facts : Leases.Occasional)
  | ca6007 (facts : GoodsLaw.DispositionFacts)
  | ca6009x2 (facts : GoodsLaw.DispositionFacts)
  | ca6014 (facts : RetailBusiness)
  | ca6015 (facts : RetailBusiness)
  | ca6021 (facts : GoodsLaw.Vending)
  deriving Repr, ToJson, FromJson

def retailCapacityAndCounterfeitPlan : RetailCapacityAndCounterfeitQuestion → Plan RegionalEffect
  | .ca6006x5 x => occasionalRows "6006.5" x
  | .ca6007 x => counterfeitRows "6007" x
  | .ca6009x2 x => counterfeitRows "6009.2" x
  | .ca6014 x => retailActorRows "6014" x
  | .ca6015 x => retailActorRows "6015" x
  | .ca6021 x => exchangeVendingRows "6021" x

abbrev retailCapacityAndCounterfeitRule := readPlan retailCapacityAndCounterfeitPlan
theorem retailCapacityAndCounterfeit_cases (key : String) (x : RetailCapacityAndCounterfeitQuestion) (v : Judgments RegionalEffect) :
    resolve (retailCapacityAndCounterfeitRule key) x = some v ↔ permits (retailCapacityAndCounterfeitRule key) x v :=
  prescribed_effect _ _ _

end TaxLaw.StateProcedureLaw
