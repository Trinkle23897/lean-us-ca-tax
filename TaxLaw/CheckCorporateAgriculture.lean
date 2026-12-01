import TaxLaw.CheckCorporateRelief
import TaxLaw.PipedUtilitiesAndPropane

namespace TaxLaw.CheckCorporate
open Lean StatutoryCheck

structure SalesRemainder where
  balanceToIncludeCents : Nat
  deriving Repr, ToJson, DecidableEq

def deductReceiptExemptions (x : SaleExemptionsLaw.Basis) :=
  (SaleExemptionsLaw.salesRemainder x).map SalesRemainder.mk

theorem sale_exemptions_leave_remainder (x : SaleExemptionsLaw.Basis) (v : SalesRemainder) :
    deductReceiptExemptions x = some v ↔
    v.balanceToIncludeCents + x.exemptReceiptsCents = x.grossReceiptsCents := by
  cases v
  simp [deductReceiptExemptions,SaleExemptionsLaw.exempt_receipts_once]

def excludedFromComputation := established "Exempt receipts cannot exceed total receipts"
  sale_exemptions_leave_remainder ⟨100000,34000⟩
def pipedAndBulkUtilities := established "Delivery date and category"
  SaleExemptionsLaw.household_and_farm_supply (SaleExemptionsLaw.deliveredHousehold 30000)

structure ProtectedTransaction where
  saleRatherThanUse : Bool
  prohibitedUnderFederalConstitution : Bool
  prohibitedUnderFederalLaw : Bool
  prohibitedUnderCaliforniaConstitution : Bool
  deriving Repr, ToJson, FromJson

def barredTax (x : ProtectedTransaction) : Products.Effect :=
  if !(x.prohibitedUnderFederalConstitution || x.prohibitedUnderFederalLaw ||
       x.prohibitedUnderCaliforniaConstitution) then .noGrant
  else if x.saleRatherThanUse then .exemptSale else .exemptUse

def IndependentlyProtected (x : ProtectedTransaction) (e : Products.Effect) :=
  let blocked := x.prohibitedUnderCaliforniaConstitution ∨ x.prohibitedUnderFederalLaw ∨
     x.prohibitedUnderFederalConstitution
  (¬blocked ∧ e = .noGrant) ∨ (blocked ∧ x.saleRatherThanUse ∧ e = .exemptSale) ∨
     (blocked ∧ ¬x.saleRatherThanUse ∧ e = .exemptUse)

theorem distinct_incidence (x : ProtectedTransaction) (e : Products.Effect) :
    some (barredTax x) = some e ↔ IndependentlyProtected x e := by
  simp [barredTax,IndependentlyProtected]
  grind

def federalOrConstitutional := established "Prohibition by superior law on this sale or use"
  distinct_incidence ⟨true,false,true,false⟩

inductive AgriculturalProduct where
  | animalLife | animalFeed | seedOrPlant | fertilizerForLand | animalDrugMedicineOrOxygen | other
  deriving Repr, ToJson, FromJson, DecidableEq

structure FarmPurpose where
  product : AgriculturalProduct
  productsOrdinarilyHumanFood : Bool
  productsIntendedAsHumanFood : Bool
  productsToBeSoldInRegularCourse : Bool
  drugForDiseasePreventionOrControlUnderReg1587 : Bool
  administeredToThoseAnimals : Bool
  deriving Repr, ToJson, FromJson

def farmTreatment (x : FarmPurpose) :=
  match x.product with
  | .animalLife => x.productsOrdinarilyHumanFood
  | .animalFeed | .seedOrPlant => x.productsOrdinarilyHumanFood || x.productsToBeSoldInRegularCourse
  | .fertilizerForLand => x.productsIntendedAsHumanFood || x.productsToBeSoldInRegularCourse
  | .animalDrugMedicineOrOxygen =>
      x.productsOrdinarilyHumanFood && x.drugForDiseasePreventionOrControlUnderReg1587 && x.administeredToThoseAnimals
  | .other => false

def FarmAllowance (x : FarmPurpose) :=
  (x.productsOrdinarilyHumanFood ∧
    (x.product ∈ [AgriculturalProduct.animalLife,.animalFeed,.seedOrPlant] ∨
     x.product = .animalDrugMedicineOrOxygen ∧ x.drugForDiseasePreventionOrControlUnderReg1587 ∧ x.administeredToThoseAnimals)) ∨
  (x.product = .fertilizerForLand ∧ x.productsIntendedAsHumanFood) ∨
  (x.productsToBeSoldInRegularCourse ∧ x.product ∈ [AgriculturalProduct.fertilizerForLand,.animalFeed,.seedOrPlant])

theorem ordinary_products_and_intended_food (x : FarmPurpose) : farmTreatment x ↔ FarmAllowance x := by
  cases k : x.product <;> simp [farmTreatment,FarmAllowance,k,and_assoc]

def farmingGoods := relief ordinary_products_and_intended_food .exemptBoth
  ⟨.fertilizerForLand,false,true,false,false,false⟩

theorem medicine_and_recipient :
    farmTreatment ⟨.animalDrugMedicineOrOxygen,true,false,false,true,true⟩ ∧
    ¬farmTreatment ⟨.animalDrugMedicineOrOxygen,true,false,false,true,false⟩ := by decide +kernel

structure EnergyInput where
  organicProductExpresslyGrownForFuel : Bool
  agriculturalForestMunicipalOrManufacturingWaste : Bool
  fuelInIndustrialFacilityReplacingOilNaturalGasOrCoal : Bool
  stillGasFromRefiningPurchasedCrude : Bool
  deriving Repr, ToJson, FromJson

def energyTreatment (e : EnergyInput) : Products.Effect :=
  if e.organicProductExpresslyGrownForFuel || (e.agriculturalForestMunicipalOrManufacturingWaste &&
       e.fuelInIndustrialFacilityReplacingOilNaturalGasOrCoal) then .exemptBoth
  else if e.stillGasFromRefiningPurchasedCrude then .exemptUse else .noGrant

def UseOrBoth (x : EnergyInput) (v : Products.Effect) :=
  let fuel := (x.fuelInIndustrialFacilityReplacingOilNaturalGasOrCoal ∧
      x.agriculturalForestMunicipalOrManufacturingWaste) ∨ x.organicProductExpresslyGrownForFuel
  (v = .exemptBoth ∧ fuel) ∨ (v = .exemptUse ∧ ¬fuel ∧ x.stillGasFromRefiningPurchasedCrude) ∨
    (v = .noGrant ∧ ¬fuel ∧ ¬x.stillGasFromRefiningPurchasedCrude)

theorem still_gas_use_only (x : EnergyInput) (v : Products.Effect) :
    some (energyTreatment x) = some v ↔ UseOrBoth x v := by
  simp [energyTreatment,UseOrBoth]
  grind

def organicAndByproducts := established "Source, substitute and end-use of fuel"
  still_gas_use_only ⟨false,false,false,true⟩

end TaxLaw.CheckCorporate
