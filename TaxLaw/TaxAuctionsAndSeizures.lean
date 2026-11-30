import TaxLaw.ReauctionOfStateProperty
namespace TaxLaw.StateProcedureLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

inductive AuthorityToSellPropertyQuestion where
  | ca11511 (facts : PropertyTaking)
  | ca30355 (facts : PropertyTaking)
  | ca32371 (facts : PropertyTaking)
  | ca38551 (facts : PropertyTaking)
  | ca43431 (facts : PropertyTaking)
  | ca45551 (facts : PropertyTaking)
  | ca46441 (facts : PropertyTaking)
  | ca50128 (facts : PropertyTaking)
  | ca55181 (facts : PropertyTaking)
  | ca60461 (facts : PropertyTaking)
  | ca60462x5 (facts : PropertyTaking)
  | ca7891 (facts : PropertyTaking)
  | ca9011 (facts : PropertyTaking)
  | ca9012x5 (facts : PropertyTaking)
  | ca6796 (facts : PropertyTaking)
  deriving Repr, ToJson, FromJson

def authorityToSellPropertyPlan : AuthorityToSellPropertyQuestion → Plan Effect
  | .ca11511 x => takeForAuctionRows "11511" "11511" false x
  | .ca30355 x => takeForAuctionRows "30355" "30355" false x
  | .ca32371 x => takeForAuctionRows "32371" "32371" false x
  | .ca38551 x => takeForAuctionRows "38551" "38551" false x
  | .ca43431 x => takeForAuctionRows "43431" "43431" false x
  | .ca45551 x => takeForAuctionRows "45551" "45551" false x
  | .ca46441 x => takeForAuctionRows "46441" "46441" false x
  | .ca50128 x => takeForAuctionRows "50128" "50128" false x
  | .ca55181 x => takeForAuctionRows "55181" "55181" false x
  | .ca60461 x => takeForAuctionRows "60461" "60461" false x
  | .ca60462x5 x => takeForAuctionRows "60462.5" "60461" true x
  | .ca7891 x => takeForAuctionRows "7891" "7891" false x
  | .ca9011 x => takeForAuctionRows "9011" "9011" false x
  | .ca9012x5 x => takeForAuctionRows "9012.5" "9011" true x
  | .ca6796 x => takeForAuctionRows "6796" "6796" false x

abbrev authorityToSellPropertyRule := readPlan authorityToSellPropertyPlan
theorem authorityToSellProperty_cases (key : String) (x : AuthorityToSellPropertyQuestion) (v : Judgments Effect) :
    resolve (authorityToSellPropertyRule key) x = some v ↔ permits (authorityToSellPropertyRule key) x v :=
  prescribed_effect _ _ _

inductive AdvertisedAuctionQuestion where
  | ca11512 (facts : PublicSaleNotice)
  | ca30356 (facts : PublicSaleNotice)
  | ca32372 (facts : PublicSaleNotice)
  | ca38552 (facts : PublicSaleNotice)
  | ca43432 (facts : PublicSaleNotice)
  | ca45552 (facts : PublicSaleNotice)
  | ca46442 (facts : PublicSaleNotice)
  | ca50129 (facts : PublicSaleNotice)
  | ca55182 (facts : PublicSaleNotice)
  | ca60462 (facts : PublicSaleNotice)
  | ca60462x6 (facts : PublicSaleNotice)
  | ca7892 (facts : PublicSaleNotice)
  | ca9012 (facts : PublicSaleNotice)
  | ca9012x6 (facts : PublicSaleNotice)
  | ca6797 (facts : PublicSaleNotice)
  | ca19262 (facts : PublicSaleNotice)
  deriving Repr, ToJson, FromJson

def advertisedAuctionPlan : AdvertisedAuctionQuestion → Plan Effect
  | .ca11512 x => noticeForSaleRows "11512" "11511" false x
  | .ca30356 x => noticeForSaleRows "30356" "30355" false x
  | .ca32372 x => noticeForSaleRows "32372" "32371" false x
  | .ca38552 x => noticeForSaleRows "38552" "38551" false x
  | .ca43432 x => noticeForSaleRows "43432" "43431" false x
  | .ca45552 x => noticeForSaleRows "45552" "45551" false x
  | .ca46442 x => noticeForSaleRows "46442" "46441" false x
  | .ca50129 x => noticeForSaleRows "50129" "50128" false x
  | .ca55182 x => noticeForSaleRows "55182" "55181" false x
  | .ca60462 x => noticeForSaleRows "60462" "60461" false x
  | .ca60462x6 x => noticeForSaleRows "60462.6" "60461" true x
  | .ca7892 x => noticeForSaleRows "7892" "7891" false x
  | .ca9012 x => noticeForSaleRows "9012" "9011" false x
  | .ca9012x6 x => noticeForSaleRows "9012.6" "9011" true x
  | .ca6797 x => noticeForSaleRows "6797" "6796" false x
  | .ca19262 x => noticeForSaleRows "19262" "19262" false x

abbrev advertisedAuctionRule := readPlan advertisedAuctionPlan
theorem advertisedAuction_cases (key : String) (x : AdvertisedAuctionQuestion) (v : Judgments Effect) :
    resolve (advertisedAuctionRule key) x = some v ↔ permits (advertisedAuctionRule key) x v :=
  prescribed_effect _ _ _

inductive AssetsAfterTaxSaleQuestion where
  | ca11513 (facts : CompletedAuction)
  | ca11514 (facts : CompletedAuction)
  | ca30357 (facts : CompletedAuction)
  | ca30358 (facts : CompletedAuction)
  | ca32373 (facts : CompletedAuction)
  | ca32374 (facts : CompletedAuction)
  | ca38553 (facts : CompletedAuction)
  | ca38554 (facts : CompletedAuction)
  | ca43433 (facts : CompletedAuction)
  | ca43434 (facts : CompletedAuction)
  | ca45553 (facts : CompletedAuction)
  | ca45554 (facts : CompletedAuction)
  | ca46443 (facts : CompletedAuction)
  | ca46444 (facts : CompletedAuction)
  | ca50130 (facts : CompletedAuction)
  | ca50131 (facts : CompletedAuction)
  | ca55183 (facts : CompletedAuction)
  | ca55184 (facts : CompletedAuction)
  | ca60463 (facts : CompletedAuction)
  | ca60464 (facts : CompletedAuction)
  | ca7894 (facts : CompletedAuction)
  | ca7893 (facts : CompletedAuction)
  | ca7895 (facts : CompletedAuction)
  | ca9013 (facts : CompletedAuction)
  | ca9014 (facts : CompletedAuction)
  | ca6798 (facts : CompletedAuction)
  | ca6799 (facts : CompletedAuction)
  | ca19263 (facts : CompletedAuction)
  deriving Repr, ToJson, FromJson

def assetsAfterTaxSalePlan : AssetsAfterTaxSaleQuestion → Plan Effect
  | .ca11513 x => dispositionOfLotRows "11513" "11511" true x
  | .ca11514 x => dispositionOfLotRows "11514" "11511" false x
  | .ca30357 x => dispositionOfLotRows "30357" "30355" true x
  | .ca30358 x => dispositionOfLotRows "30358" "30355" false x
  | .ca32373 x => dispositionOfLotRows "32373" "32371" true x
  | .ca32374 x => dispositionOfLotRows "32374" "32371" false x
  | .ca38553 x => dispositionOfLotRows "38553" "38551" true x
  | .ca38554 x => dispositionOfLotRows "38554" "38551" false x
  | .ca43433 x => dispositionOfLotRows "43433" "43431" true x
  | .ca43434 x => dispositionOfLotRows "43434" "43431" false x
  | .ca45553 x => dispositionOfLotRows "45553" "45551" true x
  | .ca45554 x => dispositionOfLotRows "45554" "45551" false x
  | .ca46443 x => dispositionOfLotRows "46443" "46441" true x
  | .ca46444 x => dispositionOfLotRows "46444" "46441" false x
  | .ca50130 x => dispositionOfLotRows "50130" "50128" true x
  | .ca50131 x => dispositionOfLotRows "50131" "50128" false x
  | .ca55183 x => dispositionOfLotRows "55183" "55181" true x
  | .ca55184 x => dispositionOfLotRows "55184" "55181" false x
  | .ca60463 x => dispositionOfLotRows "60463" "60461" true x
  | .ca60464 x => dispositionOfLotRows "60464" "60461" false x
  | .ca7894 x => dispositionOfLotRows "7894" "7891" true x
  | .ca7893 x => dispositionOfLotRows "7893" "7891" true x
  | .ca7895 x => dispositionOfLotRows "7895" "7891" false x
  | .ca9013 x => dispositionOfLotRows "9013" "9011" true x
  | .ca9014 x => dispositionOfLotRows "9014" "9011" false x
  | .ca6798 x => dispositionOfLotRows "6798" "6796" true x
  | .ca6799 x => dispositionOfLotRows "6799" "6796" false x
  | .ca19263 x => dispositionOfLotRows "19263" "19262" true x

abbrev assetsAfterTaxSaleRule := readPlan assetsAfterTaxSalePlan
theorem assetsAfterTaxSale_cases (key : String) (x : AssetsAfterTaxSaleQuestion) (v : Judgments Effect) :
    resolve (assetsAfterTaxSaleRule key) x = some v ↔ permits (assetsAfterTaxSaleRule key) x v :=
  prescribed_effect _ _ _

inductive ReauctionOfStatePropertyQuestion where
  | ca7931 (facts : SupplierResale)
  | ca7932 (facts : SupplierResale)
  | ca7933 (facts : SupplierResale)
  | ca7934 (facts : SupplierResale)
  | ca7935 (facts : SupplierResale)
  deriving Repr, ToJson, FromJson

def reauctionOfStatePropertyPlan : ReauctionOfStatePropertyQuestion → Plan Effect
  | .ca7931 x => stateVehicleResaleRows "7931" x
  | .ca7932 x => stateVehicleResaleRows "7932" x
  | .ca7933 x => stateVehicleResaleRows "7933" x
  | .ca7934 x => stateVehicleResaleRows "7934" x
  | .ca7935 x => stateVehicleResaleRows "7935" x

abbrev reauctionOfStatePropertyRule := readPlan reauctionOfStatePropertyPlan
theorem reauctionOfStateProperty_cases (key : String) (x : ReauctionOfStatePropertyQuestion) (v : Judgments Effect) :
    resolve (reauctionOfStatePropertyRule key) x = some v ↔ permits (reauctionOfStatePropertyRule key) x v :=
  prescribed_effect _ _ _

inductive ProtectedReliefPaymentQuestion where
  | ca19265x5 (facts : ReliefPaymentAccount)
  deriving Repr, ToJson, FromJson

def protectedReliefPaymentPlan : ProtectedReliefPaymentQuestion → Plan Effect
  | .ca19265x5 x => excludedReliefRows "19265.5" x

abbrev protectedReliefPaymentRule := readPlan protectedReliefPaymentPlan
theorem protectedReliefPayment_cases (key : String) (x : ProtectedReliefPaymentQuestion) (v : Judgments Effect) :
    resolve (protectedReliefPaymentRule key) x = some v ↔ permits (protectedReliefPaymentRule key) x v :=
  prescribed_effect _ _ _

end TaxLaw.StateProcedureLaw
