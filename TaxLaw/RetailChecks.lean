import TaxLaw.Market

namespace TaxLaw.Cases
open Retail
def volume (current : Nat) : Years := ⟨⟨0,0,0⟩,⟨current,0,0⟩⟩
def outSeller (ytd : Nat) : Nexus :=
  ⟨volume ytd, volume ytd, false, .none, false, false, true, false⟩

/-- CDTFA Regulation 1684 example, volumes only. We apply a 2025 date,
    situs and transaction tax independently of that historical example. -/
def jewelry (before : Nat) : Transaction2025 :=
  ⟨⟨2025,8,1⟩,.verifiedCity "Los Angeles" "Los Angeles",.purchasedOutsideUsedHere,
    {money := 90000},.ordinary,outSeller before,none,90000,90000,0,0⟩
def trigger := jewelry 49950000
def nextSale := jewelry 50040000
def market : Marketplace :=
  ⟨true,true,[.communication],[.listing,.payment],false,none,false,
    outSeller 60000000,true,false,false⟩
def facilitated := {jewelry 10000 with platform := some market}
def localSale := {jewelry 10000 with
  site := .soldAndTakenHere,
  seller := {outSeller 10000 with officeOrPlace := true, engagedInAllApplicableDistricts := true}}
def tool : Equipment := ⟨3344,true,false,true,.machinery,50,100,false,19999960000⟩
def partialMachine := {localSale with goods := .equipment tool}
def transactions : List (String × Transaction2025) :=
  [("crossing",trigger),("next-sale",nextSale),("platform",facilitated),
   ("other-state",{nextSale with paidToOtherState := 5400, dischargedUseCents := 1000}),
   ("resale",{localSale with goods := .resale ⟨true,true,true,true,true,true,true⟩}),
   ("local-sale",localSale),("equipment",partialMachine),
   ("medicine",{localSale with goods := .drug true true (.prescription true true true)}),
   ("freight",{localSale with price := {
      money := 90000, installation := 30000, freight := 6000,
      separatelyStatedDirectShipment := true, reasonableChargeOrCarrierCost := 4000}})]

set_option maxRecDepth 100000
def retail (t : Transaction2025) := (calculate t).toOption

theorem cdtfa_trigger :
    (retail trigger).map (fun r => (r.stateEconomicAfter,r.requiredUseCollection,r.buyerUseOutstanding)) =
      some (true,0,8775) ∧
    (retail nextSale).map (·.requiredUseCollection) = some 8775 := by decide +kernel

theorem platform_and_receipt :
    (retail facilitated).map (fun r => (r.sellerIsPlatform,r.requiredUseCollection)) = some (true,8775) ∧
    (retail {nextSale with paidToOtherState := 5400, dischargedUseCents := 1000}).map
      (·.buyerUseOutstanding) = some 2375 := by decide +kernel

theorem partial_remaining :
    (retail partialMachine).map (fun r => (r.tax.partialBaseCents,r.retailerSalesLiability)) =
      some (40000,7200) ∧
    (retail {localSale with goods := .equipment {tool with qualifyingHours := 49}}).map
      (·.retailerSalesLiability) = some 8775 := by decide +kernel
end TaxLaw.Cases
