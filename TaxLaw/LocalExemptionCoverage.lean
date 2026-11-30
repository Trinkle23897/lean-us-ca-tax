import TaxLaw.CertificateAndContractBranches
import TaxLaw.SaleExemptionsRules
import TaxLaw.ProductCaseAnalysis
import TaxLaw.PurchaseAndFoodBranches
import TaxLaw.PressAndHealthBranches
import TaxLaw.TransportationReliefBranches
namespace TaxLaw.SaleExemptionsLaw
open Lean
open LocalCases (LocalRule allBound)

inductive ExemptFocus where
  | supremacy | household | stateGold | precious | builder
  | farmMachine | timberMachine | propellant | gasoline | animalFeed
  | refineryGas | poultry | feedMedicine | racehorse | packaging
  | bloodUnit | freightRail | passengerLease | optionExpiry | usedDwelling
  | spaceFlight | hotFlight | schoolLunch | worship | residentMeal
  | volunteerMeals | veteranMeals | foodIce | produce | veteranFlags
  | pow | buddyPoppy | youth | handcraft | catalog
  | shelter | hospice | armyThrift | pta | museum
  | assistedFood | distress | clothes | sharedKitchen | prepaid
  | copyRight | workOrder | brochure | mailList | medicine
  | hemodialysis | mobility | oxygen | cannabis | tag
  | watercraft | leaseBoat | newMotor | buildingAway | foreignPort
  | interstate | lessor | lessee | surplus | literature
  | healthClasses | oneTrip | rail | measure | mealOrGroceries
  | phasedMachine | coinFood | coinLibrary | children | menstrual
  | calFresh | periodicals | dues | master | digitalExport
  | adaptedVehicle | militaryFacility | nursingKit | patientGift | carrierAir
  | carrierLease | usBuyer | realtyJob | plant | dealerNow
  | dealerLater | affidavit | greenCar | crossing | twoTrips
  | fineArt | galleryRebuilt | exhibit | museumGift | districtLoan
  | misuse | fuelRefund | quake | fixedSummer | fixedRenewal
  | factory
  deriving DecidableEq

def checkedItems : List ExemptFocus :=
  [.supremacy,.household,.stateGold,.precious,.builder,
   .farmMachine,.timberMachine,.propellant,.gasoline,.animalFeed,
   .refineryGas,.poultry,.feedMedicine,.racehorse,.packaging,
   .bloodUnit,.freightRail,.passengerLease,.optionExpiry,.usedDwelling,
   .spaceFlight,.hotFlight,.schoolLunch,.worship,.residentMeal,
   .volunteerMeals,.veteranMeals,.foodIce,.produce,.veteranFlags,
   .pow,.buddyPoppy,.youth,.handcraft,.catalog,
   .shelter,.hospice,.armyThrift,.pta,.museum,
   .assistedFood,.distress,.clothes,.sharedKitchen,.prepaid,
   .copyRight,.workOrder,.brochure,.mailList,.medicine,
   .hemodialysis,.mobility,.oxygen,.cannabis,.tag,
   .watercraft,.leaseBoat,.newMotor,.buildingAway,.foreignPort,
   .interstate,.lessor,.lessee,.surplus,.literature,
   .healthClasses,.oneTrip,.rail,.measure,.mealOrGroceries,
   .phasedMachine,.coinFood,.coinLibrary,.children,.menstrual,
   .calFresh,.periodicals,.dues,.master,.digitalExport,
   .adaptedVehicle,.militaryFacility,.nursingKit,.patientGift,.carrierAir,
   .carrierLease,.usBuyer,.realtyJob,.plant,.dealerNow,
   .dealerLater,.affidavit,.greenCar,.crossing,.twoTrips,
   .fineArt,.galleryRebuilt,.exhibit,.museumGift,.districtLoan,
   .misuse,.fuelRefund,.quake,.fixedSummer,.fixedRenewal,
   .factory]

def sectionPlan : ExemptFocus → LocalRule library
  | .supremacy =>
     ⟨"CA:6352@RTC6352.194136",.supremacy,_,_,Question.commodity,Reply.commodity,
       termsBranches "6352" industrialTerms,fun x => congrArg (Option.map Reply.commodity) (use_entitlement "6352" industrialTerms (commodity "6352") (individual_products "6352") x)⟩
  | .household =>
     ⟨"CA:6353@RTC6353.20117276",.household,_,_,Question.commodity,Reply.commodity,
       termsBranches "6353" industrialTerms,fun x => congrArg (Option.map Reply.commodity) (use_entitlement "6353" industrialTerms (commodity "6353") (individual_products "6353") x)⟩
  | .stateGold =>
     ⟨"CA:6354@RTC6354.198710951",.stateGold,_,_,Question.commodity,Reply.commodity,
       termsBranches "6354" industrialTerms,fun x => congrArg (Option.map Reply.commodity) (use_entitlement "6354" industrialTerms (commodity "6354") (individual_products "6354") x)⟩
  | .precious =>
     ⟨"CA:6355@RTC6355.20235111",.precious,_,_,Question.basket,Reply.basket,
       branchesBasket,fun x => congrArg (Option.map Reply.basket) (decideBasket x)⟩
  | .builder =>
     ⟨"CA:6356@RTC6356.19855914",.builder,_,_,Question.commodity,Reply.commodity,
       termsBranches "6356" industrialTerms,fun x => congrArg (Option.map Reply.commodity) (use_entitlement "6356" industrialTerms (commodity "6356") (individual_products "6356") x)⟩
  | .farmMachine =>
     ⟨"CA:6356.5@RTC6356.5.20117277",.farmMachine,_,_,Question.commodity,Reply.commodity,
       termsBranches "6356.5" industrialTerms,fun x => congrArg (Option.map Reply.commodity) (use_entitlement "6356.5" industrialTerms (commodity "6356.5") (individual_products "6356.5") x)⟩
  | .timberMachine =>
     ⟨"CA:6356.6@RTC6356.6.20117278",.timberMachine,_,_,Question.commodity,Reply.commodity,
       termsBranches "6356.6" industrialTerms,fun x => congrArg (Option.map Reply.commodity) (use_entitlement "6356.6" industrialTerms (commodity "6356.6") (individual_products "6356.6") x)⟩
  | .propellant =>
     ⟨"CA:6357@RTC6357.19721408",.propellant,_,_,Question.commodity,Reply.commodity,
       termsBranches "6357" industrialTerms,fun x => congrArg (Option.map Reply.commodity) (use_entitlement "6357" industrialTerms (commodity "6357") (individual_products "6357") x)⟩
  | .gasoline =>
     ⟨"CA:6357.7@RTC6357.7.2011619",.gasoline,_,_,Question.commodity,Reply.commodity,
       termsBranches "6357.7" industrialTerms,fun x => congrArg (Option.map Reply.commodity) (use_entitlement "6357.7" industrialTerms (commodity "6357.7") (individual_products "6357.7") x)⟩
  | .animalFeed =>
     ⟨"CA:6358@RTC6358.19992891",.animalFeed,_,_,Question.commodity,Reply.commodity,
       termsBranches "6358" industrialTerms,fun x => congrArg (Option.map Reply.commodity) (use_entitlement "6358" industrialTerms (commodity "6358") (individual_products "6358") x)⟩
  | .refineryGas =>
     ⟨"CA:6358.1@RTC6358.1.19862541",.refineryGas,_,_,Question.commodity,Reply.commodity,
       termsBranches "6358.1" industrialTerms,fun x => congrArg (Option.map Reply.commodity) (use_entitlement "6358.1" industrialTerms (commodity "6358.1") (individual_products "6358.1") x)⟩
  | .poultry =>
     ⟨"CA:6358.2@RTC6358.2.1994146199",.poultry,_,_,Question.commodity,Reply.commodity,
       termsBranches "6358.2" industrialTerms,fun x => congrArg (Option.map Reply.commodity) (use_entitlement "6358.2" industrialTerms (commodity "6358.2") (individual_products "6358.2") x)⟩
  | .feedMedicine =>
     ⟨"CA:6358.4@RTC6358.4.19956201",.feedMedicine,_,_,Question.commodity,Reply.commodity,
       termsBranches "6358.4" industrialTerms,fun x => congrArg (Option.map Reply.commodity) (use_entitlement "6358.4" industrialTerms (commodity "6358.4") (individual_products "6358.4") x)⟩
  | .racehorse =>
     ⟨"CA:6358.5@RTC6358.5.20117279",.racehorse,_,_,Question.commodity,Reply.commodity,
       termsBranches "6358.5" industrialTerms,fun x => congrArg (Option.map Reply.commodity) (use_entitlement "6358.5" industrialTerms (commodity "6358.5") (individual_products "6358.5") x)⟩
  | .packaging =>
     ⟨"CA:6364@RTC6364.19997582",.packaging,_,_,Question.commodity,Reply.commodity,
       termsBranches "6364" industrialTerms,fun x => congrArg (Option.map Reply.commodity) (use_entitlement "6364" industrialTerms (commodity "6364") (individual_products "6364") x)⟩
  | .bloodUnit =>
     ⟨"CA:6364.5@RTC6364.5.19977731",.bloodUnit,_,_,Question.commodity,Reply.commodity,
       termsBranches "6364.5" industrialTerms,fun x => congrArg (Option.map Reply.commodity) (use_entitlement "6364.5" industrialTerms (commodity "6364.5") (individual_products "6364.5") x)⟩
  | .freightRail =>
     ⟨"CA:6368.5@RTC6368.5.1963749",.freightRail,_,_,Question.commodity,Reply.commodity,
       termsBranches "6368.5" industrialTerms,fun x => congrArg (Option.map Reply.commodity) (use_entitlement "6368.5" industrialTerms (commodity "6368.5") (individual_products "6368.5") x)⟩
  | .passengerLease =>
     ⟨"CA:6368.7@RTC6368.7.198415103",.passengerLease,_,_,Question.commodity,Reply.commodity,
       termsBranches "6368.7" industrialTerms,fun x => congrArg (Option.map Reply.commodity) (use_entitlement "6368.7" industrialTerms (commodity "6368.7") (individual_products "6368.7") x)⟩
  | .optionExpiry =>
     ⟨"CA:6368.9@RTC6368.9.20035972",.optionExpiry,_,_,Question.commodity,Reply.commodity,
       termsBranches "6368.9" industrialTerms,fun x => congrArg (Option.map Reply.commodity) (use_entitlement "6368.9" industrialTerms (commodity "6368.9") (individual_products "6368.9") x)⟩
  | .usedDwelling =>
     ⟨"CA:6379@RTC6379.198630814",.usedDwelling,_,_,Question.commodity,Reply.commodity,
       termsBranches "6379" industrialTerms,fun x => congrArg (Option.map Reply.commodity) (use_entitlement "6379" industrialTerms (commodity "6379") (individual_products "6379") x)⟩
  | .spaceFlight =>
     ⟨"CA:6380@RTC6380.19983237",.spaceFlight,_,_,Question.commodity,Reply.commodity,
       termsBranches "6380" industrialTerms,fun x => congrArg (Option.map Reply.commodity) (use_entitlement "6380" industrialTerms (commodity "6380") (individual_products "6380") x)⟩
  | .hotFlight =>
     ⟨"CA:6359.1@RTC6359.1.1974156",.hotFlight,_,_,Question.meal,Reply.meal,
       termsBranches "6359.1" serviceTerms,fun x => congrArg (Option.map Reply.meal) (use_entitlement "6359.1" serviceTerms (mealEffect "6359.1") (statutory_meals "6359.1") x)⟩
  | .schoolLunch =>
     ⟨"CA:6363@RTC6363.197117415",.schoolLunch,_,_,Question.meal,Reply.meal,
       termsBranches "6363" serviceTerms,fun x => congrArg (Option.map Reply.meal) (use_entitlement "6363" serviceTerms (mealEffect "6363") (statutory_meals "6363") x)⟩
  | .worship =>
     ⟨"CA:6363.5@RTC6363.5.19761079",.worship,_,_,Question.meal,Reply.meal,
       termsBranches "6363.5" serviceTerms,fun x => congrArg (Option.map Reply.meal) (use_entitlement "6363.5" serviceTerms (mealEffect "6363.5") (statutory_meals "6363.5") x)⟩
  | .residentMeal =>
     ⟨"CA:6363.6@RTC6363.6.199591154",.residentMeal,_,_,Question.meal,Reply.meal,
       termsBranches "6363.6" serviceTerms,fun x => congrArg (Option.map Reply.meal) (use_entitlement "6363.6" serviceTerms (mealEffect "6363.6") (statutory_meals "6363.6") x)⟩
  | .volunteerMeals =>
     ⟨"CA:6363.7@RTC6363.7.19952401",.volunteerMeals,_,_,Question.meal,Reply.meal,
       termsBranches "6363.7" serviceTerms,fun x => congrArg (Option.map Reply.meal) (use_entitlement "6363.7" serviceTerms (mealEffect "6363.7") (statutory_meals "6363.7") x)⟩
  | .veteranMeals =>
     ⟨"CA:6363.8@RTC6363.8.20037211",.veteranMeals,_,_,Question.meal,Reply.meal,
       termsBranches "6363.8" serviceTerms,fun x => congrArg (Option.map Reply.meal) (use_entitlement "6363.8" serviceTerms (mealEffect "6363.8") (statutory_meals "6363.8") x)⟩
  | .foodIce =>
     ⟨"CA:6359.7@RTC6359.7.198510451",.foodIce,_,_,Question.freight,Reply.freight,
       termsBranches "6359.7" freightTerms,fun x => congrArg (Option.map Reply.freight) (use_entitlement "6359.7" freightTerms (packingRelief "6359.7") (incidental_relief "6359.7") x)⟩
  | .produce =>
     ⟨"CA:6359.8@RTC6359.8.19946241",.produce,_,_,Question.freight,Reply.freight,
       termsBranches "6359.8" freightTerms,fun x => congrArg (Option.map Reply.freight) (use_entitlement "6359.8" freightTerms (packingRelief "6359.8") (incidental_relief "6359.8") x)⟩
  | .veteranFlags =>
     ⟨"CA:6359.3@RTC6359.3.19711741",.veteranFlags,_,_,Question.charity,Reply.charity,
       termsBranches "6359.3" sellerTerms,fun x => congrArg (Option.map Reply.charity) (use_entitlement "6359.3" sellerTerms (charitable "6359.3") (sales_organization "6359.3") x)⟩
  | .pow =>
     ⟨"CA:6360@RTC6360.19721176",.pow,_,_,Question.charity,Reply.charity,
       termsBranches "6360" sellerTerms,fun x => congrArg (Option.map Reply.charity) (use_entitlement "6360" sellerTerms (charitable "6360") (sales_organization "6360") x)⟩
  | .buddyPoppy =>
     ⟨"CA:6360.1@RTC6360.1.20063641.4",.buddyPoppy,_,_,Question.charity,Reply.charity,
       termsBranches "6360.1" sellerTerms,fun x => congrArg (Option.map Reply.charity) (use_entitlement "6360.1" sellerTerms (charitable "6360.1") (sales_organization "6360.1") x)⟩
  | .youth =>
     ⟨"CA:6361@RTC6361.19901161",.youth,_,_,Question.charity,Reply.charity,
       termsBranches "6361" sellerTerms,fun x => congrArg (Option.map Reply.charity) (use_entitlement "6361" sellerTerms (charitable "6361") (sales_organization "6361") x)⟩
  | .handcraft =>
     ⟨"CA:6361.1@RTC6361.1.2004183323",.handcraft,_,_,Question.charity,Reply.charity,
       termsBranches "6361.1" sellerTerms,fun x => congrArg (Option.map Reply.charity) (use_entitlement "6361.1" sellerTerms (charitable "6361.1") (sales_organization "6361.1") x)⟩
  | .catalog =>
     ⟨"CA:6361.5@RTC6361.5.19882051",.catalog,_,_,Question.charity,Reply.charity,
       termsBranches "6361.5" sellerTerms,fun x => congrArg (Option.map Reply.charity) (use_entitlement "6361.5" sellerTerms (charitable "6361.5") (sales_organization "6361.5") x)⟩
  | .shelter =>
     ⟨"CA:6363.2@RTC6363.2.19948551",.shelter,_,_,Question.charity,Reply.charity,
       termsBranches "6363.2" sellerTerms,fun x => congrArg (Option.map Reply.charity) (use_entitlement "6363.2" sellerTerms (charitable "6363.2") (sales_organization "6363.2") x)⟩
  | .hospice =>
     ⟨"CA:6363.3@RTC6363.3.20187411",.hospice,_,_,Question.charity,Reply.charity,
       termsBranches "6363.3" sellerTerms,fun x => congrArg (Option.map Reply.charity) (use_entitlement "6363.3" sellerTerms (charitable "6363.3") (sales_organization "6363.3") x)⟩
  | .armyThrift =>
     ⟨"CA:6363.4@RTC6363.4.20222251",.armyThrift,_,_,Question.charity,Reply.charity,
       termsBranches "6363.4" sellerTerms,fun x => congrArg (Option.map Reply.charity) (use_entitlement "6363.4" sellerTerms (charitable "6363.4") (sales_organization "6363.4") x)⟩
  | .pta =>
     ⟨"CA:6370@RTC6370.198712131",.pta,_,_,Question.charity,Reply.charity,
       termsBranches "6370" sellerTerms,fun x => congrArg (Option.map Reply.charity) (use_entitlement "6370" sellerTerms (charitable "6370") (sales_organization "6370") x)⟩
  | .museum =>
     ⟨"CA:6370.5@RTC6370.5.198211681",.museum,_,_,Question.charity,Reply.charity,
       termsBranches "6370.5" sellerTerms,fun x => congrArg (Option.map Reply.charity) (use_entitlement "6370.5" sellerTerms (charitable "6370.5") (sales_organization "6370.5") x)⟩
  | .assistedFood =>
     ⟨"CA:6374@RTC6374.1972877",.assistedFood,_,_,Question.charity,Reply.charity,
       termsBranches "6374" sellerTerms,fun x => congrArg (Option.map Reply.charity) (use_entitlement "6374" sellerTerms (charitable "6374") (sales_organization "6374") x)⟩
  | .distress =>
     ⟨"CA:6375@RTC6375.198914471",.distress,_,_,Question.charity,Reply.charity,
       termsBranches "6375" sellerTerms,fun x => congrArg (Option.map Reply.charity) (use_entitlement "6375" sellerTerms (charitable "6375") (sales_organization "6375") x)⟩
  | .clothes =>
     ⟨"CA:6375.5@RTC6375.5.20073172",.clothes,_,_,Question.charity,Reply.charity,
       termsBranches "6375.5" sellerTerms,fun x => congrArg (Option.map Reply.charity) (use_entitlement "6375.5" sellerTerms (charitable "6375.5") (sales_organization "6375.5") x)⟩
  | .sharedKitchen =>
     ⟨"CA:6376.5@RTC6376.5.19806451",.sharedKitchen,_,_,Question.charity,Reply.charity,
       termsBranches "6376.5" sellerTerms,fun x => congrArg (Option.map Reply.charity) (use_entitlement "6376.5" sellerTerms (charitable "6376.5") (sales_organization "6376.5") x)⟩
  | .prepaid =>
     ⟨"CA:6362.3@RTC6362.3.19912363.3",.prepaid,_,_,Question.print,Reply.print,
       termsBranches "6362.3" publishingTerms,fun x => congrArg (Option.map Reply.print) (use_entitlement "6362.3" publishingTerms (publicationsAt "6362.3") (terms_of_publication "6362.3") x)⟩
  | .copyRight =>
     ⟨"CA:6362.4@RTC6362.4.20262315",.copyRight,_,_,Question.print,Reply.print,
       termsBranches "6362.4" publishingTerms,fun x => congrArg (Option.map Reply.print) (use_entitlement "6362.4" publishingTerms (publicationsAt "6362.4") (terms_of_publication "6362.4") x)⟩
  | .workOrder =>
     ⟨"CA:6372.1@RTC6372.1.20262317",.workOrder,_,_,Question.print,Reply.print,
       termsBranches "6372.1" publishingTerms,fun x => congrArg (Option.map Reply.print) (use_entitlement "6372.1" publishingTerms (publicationsAt "6372.1") (terms_of_publication "6372.1") x)⟩
  | .brochure =>
     ⟨"CA:6379.5@RTC6379.5.198615151",.brochure,_,_,Question.print,Reply.print,
       termsBranches "6379.5" publishingTerms,fun x => congrArg (Option.map Reply.print) (use_entitlement "6379.5" publishingTerms (publicationsAt "6379.5") (terms_of_publication "6379.5") x)⟩
  | .mailList =>
     ⟨"CA:6379.8@RTC6379.8.19934981",.mailList,_,_,Question.print,Reply.print,
       termsBranches "6379.8" publishingTerms,fun x => congrArg (Option.map Reply.print) (use_entitlement "6379.8" publishingTerms (publicationsAt "6379.8") (terms_of_publication "6379.8") x)⟩
  | .medicine =>
     ⟨"CA:6369@RTC6369.20017061",.medicine,_,_,Question.medical,Reply.medical,
       termsBranches "6369" medicalTerms,fun x => congrArg (Option.map Reply.medical) (use_entitlement "6369" medicalTerms (medicalUse "6369") (purchased_for_health "6369") x)⟩
  | .hemodialysis =>
     ⟨"CA:6369.1@RTC6369.1.19721336",.hemodialysis,_,_,Question.medical,Reply.medical,
       termsBranches "6369.1" medicalTerms,fun x => congrArg (Option.map Reply.medical) (use_entitlement "6369.1" medicalTerms (medicalUse "6369.1") (purchased_for_health "6369.1") x)⟩
  | .mobility =>
     ⟨"CA:6369.2@RTC6369.2.19926221",.mobility,_,_,Question.medical,Reply.medical,
       termsBranches "6369.2" medicalTerms,fun x => congrArg (Option.map Reply.medical) (use_entitlement "6369.2" medicalTerms (medicalUse "6369.2") (purchased_for_health "6369.2") x)⟩
  | .oxygen =>
     ⟨"CA:6369.5@RTC6369.5.198414501",.oxygen,_,_,Question.medical,Reply.medical,
       termsBranches "6369.5" medicalTerms,fun x => congrArg (Option.map Reply.medical) (use_entitlement "6369.5" medicalTerms (medicalUse "6369.5") (purchased_for_health "6369.5") x)⟩
  | .cannabis =>
     ⟨"CA:6369.6@RTC6369.6.20225612",.cannabis,_,_,Question.medical,Reply.medical,
       termsBranches "6369.6" medicalTerms,fun x => congrArg (Option.map Reply.medical) (use_entitlement "6369.6" medicalTerms (medicalUse "6369.6") (purchased_for_health "6369.6") x)⟩
  | .tag =>
     ⟨"CA:6371@RTC6371.1993881",.tag,_,_,Question.medical,Reply.medical,
       termsBranches "6371" medicalTerms,fun x => congrArg (Option.map Reply.medical) (use_entitlement "6371" medicalTerms (medicalUse "6371") (purchased_for_health "6371") x)⟩
  | .watercraft =>
     ⟨"CA:6368@RTC6368.19912363.5",.watercraft,_,_,Question.craft,Reply.craft,
       termsBranches "6368" vesselTerms,fun x => congrArg (Option.map Reply.craft) (use_entitlement "6368" vesselTerms (waterRelief "6368") (marine_qualification "6368") x)⟩
  | .leaseBoat =>
     ⟨"CA:6368.1@RTC6368.1.19912364",.leaseBoat,_,_,Question.craft,Reply.craft,
       termsBranches "6368.1" vesselTerms,fun x => congrArg (Option.map Reply.craft) (use_entitlement "6368.1" vesselTerms (waterRelief "6368.1") (marine_qualification "6368.1") x)⟩
  | .newMotor =>
     ⟨"CA:6366.2@RTC6366.2.19897622",.newMotor,_,_,Question.transfer,Reply.transfer,
       termsBranches "6366.2" transferTerms,fun x => congrArg (Option.map Reply.transfer) (use_entitlement "6366.2" transferTerms (interstateEffect "6366.2") (side_of_transaction "6366.2") x)⟩
  | .buildingAway =>
     ⟨"CA:6386@RTC6386.1970547",.buildingAway,_,_,Question.transfer,Reply.transfer,
       termsBranches "6386" transferTerms,fun x => congrArg (Option.map Reply.transfer) (use_entitlement "6386" transferTerms (interstateEffect "6386") (side_of_transaction "6386") x)⟩
  | .foreignPort =>
     ⟨"CA:6387@RTC6387.19551505",.foreignPort,_,_,Question.transfer,Reply.transfer,
       termsBranches "6387" transferTerms,fun x => congrArg (Option.map Reply.transfer) (use_entitlement "6387" transferTerms (interstateEffect "6387") (side_of_transaction "6387") x)⟩
  | .interstate =>
     ⟨"CA:6396@RTC6396.19701457",.interstate,_,_,Question.transfer,Reply.transfer,
       termsBranches "6396" transferTerms,fun x => congrArg (Option.map Reply.transfer) (use_entitlement "6396" transferTerms (interstateEffect "6396") (side_of_transaction "6396") x)⟩
  | .lessor =>
     ⟨"CA:6391@RTC6391.1967832",.lessor,_,_,Question.transfer,Reply.transfer,
       termsBranches "6391" transferTerms,fun x => congrArg (Option.map Reply.transfer) (use_entitlement "6391" transferTerms (interstateEffect "6391") (side_of_transaction "6391") x)⟩
  | .lessee =>
     ⟨"CA:6407@RTC6407.1967832",.lessee,_,_,Question.transfer,Reply.transfer,
       termsBranches "6407" transferTerms,fun x => congrArg (Option.map Reply.transfer) (use_entitlement "6407" transferTerms (interstateEffect "6407") (side_of_transaction "6407") x)⟩
  | .surplus =>
     ⟨"CA:6402@RTC6402.1947854",.surplus,_,_,Question.transfer,Reply.transfer,
       termsBranches "6402" transferTerms,fun x => congrArg (Option.map Reply.transfer) (use_entitlement "6402" transferTerms (interstateEffect "6402") (side_of_transaction "6402") x)⟩
  | .literature =>
     ⟨"CA:6408@RTC6408.197826",.literature,_,_,Question.transfer,Reply.transfer,
       termsBranches "6408" transferTerms,fun x => congrArg (Option.map Reply.transfer) (use_entitlement "6408" transferTerms (interstateEffect "6408") (side_of_transaction "6408") x)⟩
  | .healthClasses =>
     ⟨"CA:6409@RTC6409.197826",.healthClasses,_,_,Question.transfer,Reply.transfer,
       termsBranches "6409" transferTerms,fun x => congrArg (Option.map Reply.transfer) (use_entitlement "6409" transferTerms (interstateEffect "6409") (side_of_transaction "6409") x)⟩
  | .oneTrip =>
     ⟨"CA:6410@RTC6410.19867151",.oneTrip,_,_,Question.transfer,Reply.transfer,
       termsBranches "6410" transferTerms,fun x => congrArg (Option.map Reply.transfer) (use_entitlement "6410" transferTerms (interstateEffect "6410") (side_of_transaction "6410") x)⟩
  | .rail =>
     ⟨"CA:6411@RTC6411.19965501",.rail,_,_,Question.transfer,Reply.transfer,
       termsBranches "6411" transferTerms,fun x => congrArg (Option.map Reply.transfer) (use_entitlement "6411" transferTerms (interstateEffect "6411") (side_of_transaction "6411") x)⟩
  | .measure =>
     ⟨"CA:6351@RTC6351.194136",.measure,_,_,Question.remainder,Reply.remainder,
       branchesRemainder,fun x => congrArg (Option.map Reply.remainder) (decideRemainder x)⟩
  | .mealOrGroceries =>
     ⟨"CA:6359@RTC6359.20266801",.mealOrGroceries,_,_,Question.counter,Reply.counter,
       branchesCounter,fun x => congrArg (Option.map Reply.counter) (decideCounter x)⟩
  | .phasedMachine =>
     ⟨"CA:6359.2@RTC6359.2.198810293",.phasedMachine,_,_,Question.machine,Reply.machine,
       branchesMachine,fun x => congrArg (Option.map Reply.machine) (decideMachine x)⟩
  | .coinFood =>
     ⟨"CA:6359.4@RTC6359.4.19932572",.coinFood,_,_,Question.vendStatus,Reply.vendStatus,
       branchesVendStatus false,fun x => congrArg (Option.map Reply.vendStatus) (decideVendStatus false x)⟩
  | .coinLibrary =>
     ⟨"CA:6359.45@RTC6359.45.198414681",.coinLibrary,_,_,Question.vendStatus,Reply.vendStatus,
       branchesVendStatus true,fun x => congrArg (Option.map Reply.vendStatus) (decideVendStatus true x)⟩
  | .children =>
     ⟨"CA:6363.9@RTC6363.9.2021822",.children,_,_,Question.hygiene,Reply.hygiene,
       branchesHygiene true,fun x => congrArg (Option.map Reply.hygiene) (decideHygiene true x)⟩
  | .menstrual =>
     ⟨"CA:6363.10@RTC6363.10.2021823",.menstrual,_,_,Question.hygiene,Reply.hygiene,
       branchesHygiene false,fun x => congrArg (Option.map Reply.hygiene) (decideHygiene false x)⟩
  | .calFresh =>
     ⟨"CA:6373@RTC6373.201122717",.calFresh,_,_,Question.nutrition,Reply.nutrition,
       branchesNutrition,fun x => congrArg (Option.map Reply.nutrition) (decideNutrition x)⟩
  | .periodicals =>
     ⟨"CA:6362.7@RTC6362.7.19929031",.periodicals,_,_,Question.press,Reply.press,
       branchesPress false,fun x => congrArg (Option.map Reply.press) (decidePress false x)⟩
  | .dues =>
     ⟨"CA:6362.8@RTC6362.8.19929033",.dues,_,_,Question.press,Reply.press,
       branchesPress true,fun x => congrArg (Option.map Reply.press) (decidePress true x)⟩
  | .master =>
     ⟨"CA:6362.5@RTC6362.5.19829511",.master,_,_,Question.studio,Reply.studio,
       branchesStudio,fun x => congrArg (Option.map Reply.studio) (decideStudio x)⟩
  | .digitalExport =>
     ⟨"CA:6372@RTC6372.20262316",.digitalExport,_,_,Question.exported,Reply.exported,
       branchesExported,fun x => congrArg (Option.map Reply.exported) (decideExported x)⟩
  | .adaptedVehicle =>
     ⟨"CA:6369.4@RTC6369.4.20193171",.adaptedVehicle,_,_,Question.adapted,Reply.adapted,
       branchesAdapted,fun x => congrArg (Option.map Reply.adapted) (decideAdapted x)⟩
  | .militaryFacility =>
     ⟨"CA:6369.7@RTC6369.7.202143213",.militaryFacility,_,_,Question.gift,Reply.gift,
       branchesGift,fun x => congrArg (Option.map Reply.gift) (decideGift x)⟩
  | .nursingKit =>
     ⟨"CA:6370.2@RTC6370.2.20238331",.nursingKit,_,_,Question.kit,Reply.kit,
       branchesKit,fun x => congrArg (Option.map Reply.kit) (decideKit x)⟩
  | .patientGift =>
     ⟨"CA:6414@RTC6414.20249201",.patientGift,_,_,Question.patient,Reply.patient,
       branchesPatient,fun x => congrArg (Option.map Reply.patient) (decidePatient x)⟩
  | .carrierAir =>
     ⟨"CA:6366@RTC6366.20009232",.carrierAir,_,_,Question.aircraft,Reply.aircraft,
       branchesAircraft false,fun x => congrArg (Option.map Reply.aircraft) (decideAircraft false x)⟩
  | .carrierLease =>
     ⟨"CA:6366.1@RTC6366.1.20009233",.carrierLease,_,_,Question.aircraft,Reply.aircraft,
       branchesAircraft true,fun x => congrArg (Option.map Reply.aircraft) (decideAircraft true x)⟩
  | .usBuyer =>
     ⟨"CA:6381@RTC6381.198630815",.usBuyer,_,_,Question.publicSale,Reply.publicSale,
       branchesPublicSale,fun x => congrArg (Option.map Reply.publicSale) (decidePublicSale x)⟩
  | .realtyJob =>
     ⟨"CA:6384@RTC6384.1955795",.realtyJob,_,_,Question.publicSale,Reply.publicSale,
       branchesPublicSale,fun x => congrArg (Option.map Reply.publicSale) (decidePublicSale x)⟩
  | .plant =>
     ⟨"CA:6388@RTC6388.198312865",.plant,_,_,Question.truck,Reply.truck,
       branchesTruck .plant,fun x => congrArg (Option.map Reply.truck) (decideTruck .plant x)⟩
  | .dealerNow =>
     ⟨"CA:6388.5@RTC6388.5.20234271",.dealerNow,_,_,Question.truck,Reply.truck,
       branchesTruck .interimDealer,fun x => congrArg (Option.map Reply.truck) (decideTruck .interimDealer x)⟩
  | .dealerLater =>
     ⟨"CA:6388.5@RTC6388.5.20234272",.dealerLater,_,_,Question.truck,Reply.truck,
       branchesTruck .successorDealer,fun x => congrArg (Option.map Reply.truck) (decideTruck .successorDealer x)⟩
  | .affidavit =>
     ⟨"CA:6388.3@RTC6388.3.198511521",.affidavit,_,_,Question.form,Reply.form,
       branchesForm,fun x => congrArg (Option.map Reply.form) (decideForm x)⟩
  | .greenCar =>
     ⟨"CA:6368.2@RTC6368.2.20223755",.greenCar,_,_,Question.carAward,Reply.carAward,
       branchesCarAward,fun x => congrArg (Option.map Reply.carAward) (decideCarAward x)⟩
  | .crossing =>
     ⟨"CA:6357.5@RTC6357.5.19929051",.crossing,_,_,Question.flight,Reply.flight,
       branchesFlight,fun x => congrArg (Option.map Reply.flight) (decideFlight x)⟩
  | .twoTrips =>
     ⟨"CA:6405@RTC6405.20073421",.twoTrips,_,_,Question.entries,Reply.entries,
       branchesEntries,fun x => congrArg (Option.map Reply.entries) (decideEntries x)⟩
  | .fineArt =>
     ⟨"CA:6365@RTC6365.20062811",.fineArt,_,_,Question.art,Reply.art,
       branchesArt,fun x => congrArg (Option.map Reply.art) (decideArt x)⟩
  | .galleryRebuilt =>
     ⟨"CA:6366.3@RTC6366.3.198712662",.galleryRebuilt,_,_,Question.display,Reply.display,
       branchesDisplay false,fun x => congrArg (Option.map Reply.display) (decideDisplay false x)⟩
  | .exhibit =>
     ⟨"CA:6366.4@RTC6366.4.2017561226",.exhibit,_,_,Question.display,Reply.display,
       branchesDisplay true,fun x => congrArg (Option.map Reply.display) (decideDisplay true x)⟩
  | .museumGift =>
     ⟨"CA:6403@RTC6403.198913871",.museumGift,_,_,Question.donation,Reply.donation,
       branchesDonation,fun x => congrArg (Option.map Reply.donation) (decideDonation x)⟩
  | .districtLoan =>
     ⟨"CA:6404@RTC6404.1983143215",.districtLoan,_,_,Question.loan,Reply.loan,
       branchesLoan,fun x => congrArg (Option.map Reply.loan) (decideLoan x)⟩
  | .misuse =>
     ⟨"CA:6421@RTC6421.19896544",.misuse,_,_,Question.deviate,Reply.deviate,
       branchesDeviate,fun x => congrArg (Option.map Reply.deviate) (decideDeviate x)⟩
  | .fuelRefund =>
     ⟨"CA:6423@RTC6423.19896545",.fuelRefund,_,_,Question.declaration,Reply.declaration,
       branchesDeclaration,fun x => congrArg (Option.map Reply.declaration) (decideDeclaration x)⟩
  | .quake =>
     ⟨"CA:6376@RTC6376.1989144",.quake,_,_,Question.orders,Reply.orders,
       branchesOrders .quake,fun x => congrArg (Option.map Reply.orders) (decideOrders .quake x)⟩
  | .fixedSummer =>
     ⟨"CA:6376.1@RTC6376.1.2006538616",.fixedSummer,_,_,Question.orders,Reply.orders,
       branchesOrders .july1991,fun x => congrArg (Option.map Reply.orders) (decideOrders .july1991 x)⟩
  | .fixedRenewal =>
     ⟨"CA:6376.2@RTC6376.2.1993735",.fixedRenewal,_,_,Question.orders,Reply.orders,
       branchesOrders .july1993,fun x => congrArg (Option.map Reply.orders) (decideOrders .july1993 x)⟩
  | .factory =>
     ⟨"CA:6377.1@RTC6377.1.20183760",.factory,_,_,Question.asset,Reply.asset,
       branchesAsset,fun x => congrArg (Option.map Reply.asset) (decideAsset x)⟩

variable (sources : ExemptFocus → Paragraphs.Page)
def sourceKeys := LocalCases.keys sources checkedItems
def localCertificates (src : allBound sectionPlan sources) :=
     checkedItems.map (LocalCases.certify sectionPlan sources src)
theorem local_sections_complete (src : allBound sectionPlan sources) :
     Whole.complete (sourceKeys sources) (localCertificates sources src) 2025 :=
    LocalCases.table_complete _ _ _ src (by intro h; cases h)
end TaxLaw.SaleExemptionsLaw
