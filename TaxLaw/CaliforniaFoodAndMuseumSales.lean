import TaxLaw.RetailMuseumCollections
namespace TaxLaw.StateProcedureLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

inductive DiningAndFoodGoodsQuestion where
  | ca6359 (facts : Dine.Counter)
  | ca6363 (facts : StudentSale)
  | ca6363x5 (facts : ReligiousMeal)
  | ca6363x6 (facts : SaleExemptionsLaw.ResidentOrder)
  | ca6359x8 (facts : SaleExemptionsLaw.PackedFreight)
  | ca6364 (facts : PackedSale)
  | ca6373 (facts : FoodBenefitPeriod)
  deriving Repr, ToJson, FromJson

def diningAndFoodGoodsPlan : DiningAndFoodGoodsQuestion → Plan RegionalEffect
  | .ca6359 x => foodCounterRows "6359" x
  | .ca6363 x => studentMealRows "6363" x
  | .ca6363x5 x => religiousMealRows "6363.5" x
  | .ca6363x6 x => residentMealRows "6363.6" x
  | .ca6359x8 x => produceShippingRows "6359.8" x
  | .ca6364 x => packageSaleRows "6364" x
  | .ca6373 x => benefitPeriodRows "6373" x

abbrev diningAndFoodGoodsRule := readPlan diningAndFoodGoodsPlan
theorem diningAndFoodGoods_cases (key : String) (x : DiningAndFoodGoodsQuestion) (v : Judgments RegionalEffect) :
    resolve (diningAndFoodGoodsRule key) x = some v ↔ permits (diningAndFoodGoodsRule key) x v :=
  prescribed_effect _ _ _

inductive VolunteerAndMachineSalesQuestion where
  | ca6361 (facts : SaleExemptionsLaw.EventSale)
  | ca6361x1 (facts : SaleExemptionsLaw.Artwork)
  | ca6370 (facts : AuxiliarySale)
  | ca6370x5 (facts : AuxiliarySale)
  | ca6359x2 (facts : CharityMachines)
  | ca6359x4 (facts : CharityMachines)
  | ca6359x45 (facts : CharityMachines)
  | ca6363x3 (facts : ThriftReceipts)
  | ca6363x4 (facts : (Bool × Bool × Bool))
  | ca6375x5 (facts : ChildrenClothing)
  deriving Repr, ToJson, FromJson

def volunteerAndMachineSalesPlan : VolunteerAndMachineSalesQuestion → Plan RegionalEffect
  | .ca6361 x => youthRows "6361" x
  | .ca6361x1 x => memberArtRows "6361.1" x
  | .ca6370 x => auxiliarySaleRows "6370" x
  | .ca6370x5 x => auxiliarySaleRows "6370.5" x
  | .ca6359x2 x => machineSaleRows "6359.2" x
  | .ca6359x4 x => machineSaleRows "6359.4" x
  | .ca6359x45 x => machineSaleRows "6359.45" x
  | .ca6363x3 x => serviceShopRows "6363.3" x
  | .ca6363x4 x => militaryShopRows "6363.4" x
  | .ca6375x5 x => schoolClothingRows "6375.5" x

abbrev volunteerAndMachineSalesRule := readPlan volunteerAndMachineSalesPlan
theorem volunteerAndMachineSales_cases (key : String) (x : VolunteerAndMachineSalesQuestion) (v : Judgments RegionalEffect) :
    resolve (volunteerAndMachineSalesRule key) x = some v ↔ permits (volunteerAndMachineSalesRule key) x v :=
  prescribed_effect _ _ _

inductive CollectionAndSchoolLoansQuestion where
  | ca6365 (facts : PermanentPiece)
  | ca6366x3 (facts : GalleryReplacement)
  | ca6366x4 (facts : SaleExemptionsLaw.GalleryGoods)
  | ca6404 (facts : Shops.Lend)
  deriving Repr, ToJson, FromJson

def collectionAndSchoolLoansPlan : CollectionAndSchoolLoansQuestion → Plan RegionalEffect
  | .ca6365 x => artCollectionRows "6365" x
  | .ca6366x3 x => galleryRows "6366.3" x
  | .ca6366x4 x => exhibitRows "6366.4" x
  | .ca6404 x => classroomRows "6404" x

abbrev collectionAndSchoolLoansRule := readPlan collectionAndSchoolLoansPlan
theorem collectionAndSchoolLoans_cases (key : String) (x : CollectionAndSchoolLoansQuestion) (v : Judgments RegionalEffect) :
    resolve (collectionAndSchoolLoansRule key) x = some v ↔ permits (collectionAndSchoolLoansRule key) x v :=
  prescribed_effect _ _ _

end TaxLaw.StateProcedureLaw
