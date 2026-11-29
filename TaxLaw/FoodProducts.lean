import TaxLaw.RetailChecks
import TaxLaw.SourceReading

namespace TaxLaw.Products
open Lean California SourceReading

inductive Food where
  | grocery | milk | plainJuiceOrWater | statutoryInfantFormula
  | alcohol | carbonated | medicinal | dietarySupplement | cannabis | other
  deriving Repr, ToJson, FromJson, DecidableEq
def humanFood : Food → Bool
  | .grocery | .milk | .plainJuiceOrWater | .statutoryInfantFormula => true
  | _ => false

inductive Entrance where
  | noCharge | nationalOrStateParkOrMonument | marinaCampgroundOrRV | otherCharged
  deriving Repr, ToJson, FromJson, DecidableEq

structure SellerFood where
  grossReceipts : Nat
  foodReceipts : Nat
  retailFoodSales : Nat
  taxableUnder1_2_3_7 : Nat
  elected : Bool
  recordsSupportSeparateAccounting : Bool
  deriving Repr, ToJson, FromJson

structure Counter where
  item : Food
  forHumanConsumption : Bool
  servedMeal : Bool
  tableOrTableware : Bool
  parkingForImmediateConsumption : Bool
  paidEntrance : Entrance
  suitableHere : Bool
  style : Retail.FoodKind
  preparedToSellHeated : Bool
  soldTemperature : Int
  ambientTemperature : Int
  separatePrice : Bool
  seller : SellerFood
  deriving Repr, ToJson, FromJson

def foodFacts (s : Counter) : Sales.Food :=
  let p := s.seller
  ⟨humanFood s.item && s.forHumanConsumption,s.servedMeal,s.tableOrTableware,
   s.parkingForImmediateConsumption,s.paidEntrance == .otherCharged,
   Retail.hot s.style s.preparedToSellHeated (s.soldTemperature > s.ambientTemperature) s.separatePrice,
   s.suitableHere,p.grossReceipts,p.foodReceipts,p.retailFoodSales,p.taxableUnder1_2_3_7,
   p.elected && p.recordsSupportSeparateAccounting⟩

def normalFood (x : Counter) :=
  (Sales.foodExempt (foodFacts x),x.seller.elected && !x.seller.recordsSupportSeparateAccounting)
def nonVending : Article "CA:6359" :=
  ⟨direct (fun x : Counter => x.seller.foodReceipts ≤ x.seller.grossReceipts &&
      x.seller.taxableUnder1_2_3_7 ≤ x.seller.retailFoodSales) normalFood⟩

def takeaway (covered : Nat) (documented : Bool) : Counter :=
  ⟨.grocery,true,false,false,false,.noCharge,true,.bakery,true,65,22,true,
   ⟨125000,110000,100000,covered,true,documented⟩⟩
theorem election_and_heat :
    normalFood (takeaway 80000 false) = (true,true) ∧
    normalFood (takeaway 80001 false) = (false,true) ∧
    normalFood (takeaway 80001 true) = (true,false) ∧
    normalFood {takeaway 80001 true with style := .soupOrBroth} = (false,false) :=
  by decide +kernel

inductive SpecialMeal where
  | air (interstateOrForeignCarrier toOrByCarrier hotPrepared consumedByPassengerAboard : Bool)
  | school (enumeratedServer student : Bool) (site : Entrance)
  | worship (exemptOrg eventRaisesRevenue actuallyUsed : Bool)
  | facility (residentOrPatientConsumes licensedOrPermitted : Bool)
  | seniorResidence (residentConsumes monthlyRoomBoardAllPrincipal : Bool) (youngest : Nat)
      (publiclyFinancedPrimarilyOlder : Bool)
  | delivered (nonprofitVolunteer homeboundElderlyOrDisabled : Bool)
  | veteran (nonprofit eventRaisesRevenue actuallyUsed : Bool)
  deriving Repr, ToJson, FromJson

def mealProvision : SpecialMeal → String
  | .air .. => "6359.1" | .school .. => "6363" | .worship .. => "6363.5"
  | .facility .. | .seniorResidence .. => "6363.6"
  | .delivered .. => "6363.7" | .veteran .. => "6363.8"
def specialMeal : SpecialMeal → Bool
  | .air c v h a => c && v && h && a
  | .school s student place => s && student && (place == .noCharge || place == .nationalOrStateParkOrMonument)
  | .worship org event used | .veteran org event used => org && event && used
  | .facility resident permission => resident && permission
  | .seniorResidence resident monthly age publicFund => resident && (publicFund || (monthly && age ≥ 62))
  | .delivered volunteer recipient => volunteer && recipient

def mealRule (code : String) := direct (fun m => mealProvision m == code) specialMeal
def aboard : Article "CA:6359.1" := ⟨mealRule "6359.1"⟩
def students : Article "CA:6363" := ⟨mealRule "6363"⟩
def worship : Article "CA:6363.5" := ⟨mealRule "6363.5"⟩
def resident : Article "CA:6363.6" := ⟨mealRule "6363.6"⟩
def mealsDelivered : Article "CA:6363.7" := ⟨mealRule "6363.7"⟩
def veteransMeal : Article "CA:6363.8" := ⟨mealRule "6363.8"⟩

def ice : Article "CA:6359.7" :=
  ⟨direct (fun iceOrDryIcePackingAndShipping : Bool × Bool => iceOrDryIcePackingAndShipping.1)
    (fun humanFoodByCarrier => humanFoodByCarrier.2)⟩
def packing : Article "CA:6359.8" :=
  ⟨direct (fun carrierShipsHumanProduce : Bool × Bool × Bool => carrierShipsHumanProduce.1)
    (fun carbonDioxideNotWithConsumerOrNonreturnableEnclosure =>
     carbonDioxideNotWithConsumerOrNonreturnableEnclosure.2.1 || carbonDioxideNotWithConsumerOrNonreturnableEnclosure.2.2)⟩
def diapers : Article "CA:6363.9" :=
  ⟨direct (fun x : Date × Bool => x.1.valid) (fun x => Retail.hygieneExempt x.1.stamp (.diapers x.2))⟩
def menstrual : Article "CA:6363.10" :=
  ⟨direct (fun x : Date × Retail.Hygiene => x.1.valid && x.2 != .diapers true)
    (fun x => Retail.hygieneExempt x.1.stamp x.2)⟩
end TaxLaw.Products
