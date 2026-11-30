import TaxLaw.FactoryAndFilmEquipment
namespace TaxLaw.StateProcedureLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

inductive IndustrySupplyPurchasesQuestion where
  | ca411 (facts : HusbandryTool)
  | ca6353 (facts : SaleExemptionsLaw.UtilitySupply)
  | ca6355 (facts : IndexedMetalTrade)
  | ca6356x5 (facts : HarvestMachine)
  | ca6356x6 (facts : HarvestMachine)
  | ca6357x7 (facts : (RetailFuelClass × GeneralSalesLayers))
  deriving Repr, ToJson, FromJson

def industrySupplyPurchasesPlan : IndustrySupplyPurchasesQuestion → Plan RegionalEffect
  | .ca411 x => husbandryRows "411" x
  | .ca6353 x => pipedSupplyRows "6353" x
  | .ca6355 x => metalMarketRows "6355" x
  | .ca6356x5 x => harvestRows "6356.5" x
  | .ca6356x6 x => harvestRows "6356.6" x
  | .ca6357x7 x => gasolineSalesRows "6357.7" x

abbrev industrySupplyPurchasesRule := readPlan industrySupplyPurchasesPlan
theorem industrySupplyPurchases_cases (key : String) (x : IndustrySupplyPurchasesQuestion) (v : Judgments RegionalEffect) :
    resolve (industrySupplyPurchasesRule key) x = some v ↔ permits (industrySupplyPurchasesRule key) x v :=
  prescribed_effect _ _ _

inductive HistoricContractReliefQuestion where
  | ca6368x9 (facts : LeaseOption)
  | ca6376 (facts : FixedLeaseOrPurchase)
  | ca6376x1 (facts : FixedLeaseOrPurchase)
  | ca6376x2 (facts : FixedLeaseOrPurchase)
  deriving Repr, ToJson, FromJson

def historicContractReliefPlan : HistoricContractReliefQuestion → Plan RegionalEffect
  | .ca6368x9 x => equipmentOptionRows "6368.9" x
  | .ca6376 x => fixedTransactionRows "6376" .quake x
  | .ca6376x1 x => fixedTransactionRows "6376.1" .july1991 x
  | .ca6376x2 x => fixedTransactionRows "6376.2" .july1993 x

abbrev historicContractReliefRule := readPlan historicContractReliefPlan
theorem historicContractRelief_cases (key : String) (x : HistoricContractReliefQuestion) (v : Judgments RegionalEffect) :
    resolve (historicContractReliefRule key) x = some v ↔ permits (historicContractReliefRule key) x v :=
  prescribed_effect _ _ _

inductive FactoryAndMediaEquipmentQuestion where
  | ca6377x1 (facts : IndustryReview)
  | ca6378 (facts : FilmEquipment)
  deriving Repr, ToJson, FromJson

def factoryAndMediaEquipmentPlan : FactoryAndMediaEquipmentQuestion → Plan RegionalEffect
  | .ca6377x1 x => factoryRows "6377.1" x
  | .ca6378 x => filmEquipmentRows "6378" x

abbrev factoryAndMediaEquipmentRule := readPlan factoryAndMediaEquipmentPlan
theorem factoryAndMediaEquipment_cases (key : String) (x : FactoryAndMediaEquipmentQuestion) (v : Judgments RegionalEffect) :
    resolve (factoryAndMediaEquipmentRule key) x = some v ↔ permits (factoryAndMediaEquipmentRule key) x v :=
  prescribed_effect _ _ _

end TaxLaw.StateProcedureLaw
