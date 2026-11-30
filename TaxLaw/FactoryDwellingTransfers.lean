import TaxLaw.RegionalAgencyRights
import TaxLaw.ResidentialUnit
import TaxLaw.SalesOfTransport
import TaxLaw.SalesRefundRecipients

namespace TaxLaw.StateProcedureLaw
open Lean CodeConstructionLaw
open California (Date)

def measured (applies : Bool) (a : Rat) : List (Norm RegionalEffect) :=
  [clause applies False (regionalMoney a)]
def seek (applies : Bool) (why : String) : List (Norm RegionalEffect) :=
  [clause applies False (.review why)]

def cooperativeRows (src : String) (q : Shops.Cooperative) : Plan RegionalEffect :=
  let net := GoodsLaw.membership q
  ⟨src,[
    seek net.isNone "Check cost, initial or periodic dues and membership labor within total." ++
      regionalRow (Shops.cooperative q) "Deduct qualifying fees and monthly labor only above property cost." ++
      regionalAmount net.isSome (net.getD 0),
    regionalRow (Shops.cooperative q) "Lawful producer or consumer cooperative. Shareholder mutual benefit and welfare or equitable patronage allocation, with at most 5% capital stock interest from corporate surplus."]⟩
def cooperativeShop : Shops.Cooperative := ⟨true,true,500,7000,6000,700,450⟩

def carReturnRows (src : String) (later : Bool) (q : Shops.Cancellation) : Plan RegionalEffect :=
  let excluded := GoodsLaw.adjustedCar later q
  ⟨src,[
    regionalRow (excluded.isSome && q.usedVehicle11713_21or1784_43)
      (if later then "Exclude refunded price and Civil Code §1784.43 restocking fee."
       else "Exclude refunded price and Vehicle Code §11713.21 option price.") ++
      regionalAmount excluded.isSome (excluded.getD 0),
    seek excluded.isNone "Verify operative version and transaction date." ++
      [clause later False (.begins ⟨2026,10,1⟩),clause (!later) False (.deadline ⟨2026,9,30⟩)]]⟩
def cancellationDeal (later : Bool) : Shops.Cancellation :=
  ⟨if later then ⟨2026,10,1⟩ else ⟨2026,9,30⟩,true,123000,700,1000⟩

def schoolBuildingRows (src : String) (q : GoodsLaw.School) : Plan RegionalEffect :=
  let p := GoodsLaw.modulesAndSite q
  let yes := p.isSome
  ⟨src,[
    measured yes (((p.getD (0,0)).1 : Rat)/100),
    regionalRow yes "Qualifying factory-built school building.",
    regionalRow yes "Use retailer place of business under §7205 regardless of installation or permanent foundation."]⟩
def schoolBuilding : GoodsLaw.School := ⟨true,true,true,true,15,true,true,90000000⟩

inductive HousingModule where
  | roomBoxes | twoModuleLivingUnit | habitableCore | other
  deriving Repr, ToJson, FromJson, DecidableEq
structure HousingPackage where
  moduleKind : HousingModule
  offsiteConcealedHousingForOnsiteAssembly : Bool
  commissionRules19990 : Bool
  localCode : Bool
  localApprovalAndInspectionDuringManufactureAtFactory : Bool
  mobilehome18008 : Bool
  lumberOnlyShareIfPrecut : Option (Nat × Nat)
  incompletePanelPackage : Bool
  separatelyPurchasedPorchOrAwning : Bool
  consumerPrice : Nat
  writtenCertificate : Bool
  differentUse : Bool
  deriving Repr, ToJson, FromJson
def housingFacts (p : HousingPackage) : GoodsLaw.Housing :=
  ⟨p.offsiteConcealedHousingForOnsiteAssembly,
    p.commissionRules19990 || (p.localCode && p.localApprovalAndInspectionDuringManufactureAtFactory),
    p.moduleKind != .other,p.mobilehome18008,p.lumberOnlyShareIfPrecut,p.incompletePanelPackage,
    p.separatelyPurchasedPorchOrAwning,p.consumerPrice,p.writtenCertificate,p.differentUse⟩
def packageRows (src : String) (p : HousingPackage) : Plan RegionalEffect :=
  let q := housingFacts p
  let answer := GoodsLaw.dwell q
  let amounts := answer.getD none
  let included := amounts.isSome
  let base := amounts.getD (0,0)
  let excludedLumber := q.lumberOnlyShareIfPrecut.any (fun r => 2*r.1 > r.2)
  let row := regionalRow
  ⟨src,[
    measured included ((base.1 : Rat)/100) ++ seek answer.isNone "Verify precut lumber share.",
    row included "Factory-built housing.",
    row (q.concealedOffsiteResidentialOrCareComponent && q.compliantCommissionRulesOrLocalInspectionAtManufacture)
      "Offsite residential or care construction with inaccessible concealed processes qualifies subject to exclusions.",
    row (p.moduleKind == .roomBoxes) "Modular housing.",
    row (p.moduleKind == .twoModuleLivingUnit) "Sectionalized housing.",
    row (p.moduleKind == .habitableCore) "Modular, utility or wet core.",
    row (q.mobilehome18008 || excludedLumber || q.panelizedIncompletePackage || q.separatePorchOrAwning) "Excluded configuration.",
    row q.mobilehome18008 "Mobilehome excluded.",
    row excludedLumber "More than half precut lumber only.",
    row q.panelizedIncompletePackage "Panelized construction without complete package.",
    row q.separatePorchOrAwning "Porch or awning outside original purchase.",
    row (included && p.writtenCertificate && p.differentUse) "Buyer owes on remaining sixty percent." ++
      measured included ((base.2 : Rat)/100)]⟩
def homePackage : HousingPackage :=
  ⟨.roomBoxes,true,true,false,false,false,some (50,100),false,false,4500000,true,true⟩

/-- Amounts include integral installed items. The filed period is determined by the
    date below. For dealer foundation installation, Regulation 1610.2(b)(3)(B)3
    uses the earlier of delivery of possession and closing escrow. -/
structure ResidentialPurchase where
  home : GoodsLaw.UnitFacts
  sale : Date
  dealerInstallsFoundation : Bool
  possessionDelivered : Option Date
  escrowClosed : Option Date
  deriving Repr, ToJson, FromJson
def residentialPeriodDate (base : Bool) (p : ResidentialPurchase) : Option Date := do
  guard (GoodsLaw.newOccupancy base p.home)
  if base && p.home.licensedDealer18002_6 && p.dealerInstallsFoundation then
    guard (p.possessionDelivered.all Date.valid && p.escrowClosed.all Date.valid)
    let d ← p.possessionDelivered.orElse (fun _ => p.escrowClosed)
    return Procedure.earlier d p.escrowClosed
  guard p.sale.valid
  return p.sale
def residenceMeasureRows (src : String) (base : Bool) (p : ResidentialPurchase) : Plan RegionalEffect :=
  let q := p.home
  let yes := GoodsLaw.newOccupancy base q
  let special := yes && base && q.licensedDealer18002_6
  let exception := special && p.dealerInstallsFoundation
  let date := residentialPeriodDate base p
  let amount := 75 * GoodsLaw.acquired q
  let recover := yes && GoodsLaw.recapture q
  let valid := (GoodsLaw.residential base q).isSome
  let row := regionalRow
  let first := measured yes ((amount : Rat)/100) ++
    row (yes && q.otherwiseTaxableSale && !q.manufacturer) "Retailer is the consumer." ++
    row (yes && q.manufacturer) "Direct manufacturer sale. Use the comparable in-state price to a retailer-consumer."
  let report := row yes "Retailer may give a resale certificate." ++
    row (yes && !exception) "Report purchase with the return for the sale period." ++
    [clause (date.isSome && !exception) False (.begins (date.getD p.sale))] ++
    seek (yes && date.isNone) "Verify date fixing the reporting period."
  let dealer := row special "Licensed dealer is a retailer-consumer regardless of who installs." ++
    row exception "Report for the installation period." ++
    [clause (exception && date.isSome) False (.begins (date.getD p.sale))]
  let remaining := [
    row q.typeUnder18008Or18211 "Mobilehome under Health and Safety Code §§18008, 18211.",
    row recover "Purchaser owes tax on the purchaser price less the reduced measure." ++
      measured (recover && valid) (((100*q.toPurchaser - amount : Nat) : Rat)/100) ++
      seek (!valid) "Reduced measure exceeds purchaser price.",
    row (GoodsLaw.usedAfter base q) "Qualified initial sale exempts both later sale and use of used mobilehome."]
  ⟨src,[first,report] ++ (if base then [dealer] else []) ++ remaining⟩
def newManufacturedPurchase (base : Bool) : ResidentialPurchase :=
  ⟨⟨true,true,none,true,GoodsLaw.path base,true,false,true,true,6000000,0,9000000,true,true,false⟩,
   ⟨2026,3,31⟩,base,some ⟨2026,4,1⟩,some ⟨2026,4,2⟩⟩

structure HomeGuideSale where
  on : Date
  used18014 : Bool
  registeredOrLegalOwner : Bool
  licensedDealerAsAgent : Bool
  broker10131_6 : Bool
  buyerRemitsToHCD : Bool
  historical6276Applies : Bool
  contractIncludingExtrasDocumentationAndEscrow : Nat
  separatelyStatedEscrow : Nat
  approvedModelValue : Option Nat
  approvedHighestAgeSize : Option Nat
  purchaseDocuments : Bool
  deriving Repr, ToJson, FromJson
def homeGuideInputs (q : HomeGuideSale) : Transport.Mobile :=
  ⟨q.historical6276Applies,q.used18014,q.contractIncludingExtrasDocumentationAndEscrow,
    q.separatelyStatedEscrow,q.approvedModelValue,q.approvedHighestAgeSize,q.purchaseDocuments⟩
def homeGuideApplies (historical : Bool) (q : HomeGuideSale) :=
  q.on.valid && q.on.stamp ≥ 19860101 &&
    (!historical || (q.historical6276Applies && q.on.stamp < 19910801))
def eligibleGuideTransfer (historical : Bool) (q : HomeGuideSale) :=
  homeGuideApplies historical q && q.used18014 &&
    (historical || q.buyerRemitsToHCD || (q.registeredOrLegalOwner && (q.licensedDealerAsAgent || q.broker10131_6)))
def guideAmount (historical : Bool) (q : HomeGuideSale) : Option Nat := do
  guard (eligibleGuideTransfer historical q &&
    q.separatelyStatedEscrow ≤ q.contractIncludingExtrasDocumentationAndEscrow)
  Transport.usedPrice (homeGuideInputs q)
def guideRows (src : String) (historical : Bool) (q : HomeGuideSale) : Plan RegionalEffect :=
  let scope := homeGuideApplies historical q
  let eligible := eligibleGuideTransfer historical q
  let actual := GoodsLaw.excludingFee ⟨true,q.contractIncludingExtrasDocumentationAndEscrow,q.separatelyStatedEscrow⟩
  let a := guideAmount historical q
  ⟨src,[
    regionalRow scope "Board approves recognized guides by regulation." ++
      regionalRow eligible "Cap guide value at actual price. Use highest age-and-size guide value if model or manufacturer unlisted." ++
      regionalAmount a.isSome (a.getD 0) ++
      seek (eligible && a.isNone) "Check guide and purchase documents." ++
      seek (!scope) "Verify date and authority. Section 6276 repeal operative August 1, 1991.",
    regionalRow scope "Remove separately stated escrow on new or used mobilehome." ++
      regionalAmount (scope && actual.isSome) q.separatelyStatedEscrow ++
      seek (scope && actual.isNone) "Verify included escrow amount.",
    regionalRow scope "Actual contract price includes location, accessories, furnishings and documentation fees." ++
      regionalAmount (scope && actual.isSome) (actual.getD 0)]⟩
def guideTransfer (historical : Bool) : HomeGuideSale :=
  ⟨⟨if historical then 1990 else 2025,10,2⟩,true,true,true,false,false,historical,
   5600000,50000,none,some 5700000,true⟩
def homeReimbursementRows (src : String) (q : Procedure.MobileRefund) : Plan RegionalEffect :=
  let valid := q.registrationTransferred.valid && q.claimed.valid && q.registrationTransferred.stamp ≤ q.claimed.stamp
  let eligible := valid && Procedure.mobile.trigger q
  ⟨src,[
    regionalRow eligible "Refund purchaser's documented overpayment on nonvehicle items." ++
      regionalAmount eligible q.overpaidOnNonVehicleItemsUnder6012and6276 ++ seek (!valid) "Verify transfer and claim dates.",
    [clause True False (.deadline ⟨1982,12,31⟩)]]⟩
def historicalHomeClaim : Procedure.MobileRefund := ⟨true,⟨1979,12,31⟩,5000,⟨1982,12,31⟩⟩

theorem cooperator_and_prebuilt_thresholds :
    GoodsLaw.membership cooperativeShop = some 6000 ∧
    GoodsLaw.membership {cooperativeShop with interestBP := 501} = some 7000 ∧
    GoodsLaw.dwell (housingFacts homePackage) = some (some (180000000,270000000)) ∧
    GoodsLaw.dwell (housingFacts {homePackage with lumberOnlyShareIfPrecut := some (51,100)}) = some none :=
  by decide +kernel
theorem cancellation_october_switch :
    GoodsLaw.adjustedCar false (cancellationDeal false) = some 123700 ∧
    GoodsLaw.adjustedCar true (cancellationDeal true) = some 124000 ∧
    GoodsLaw.adjustedCar false (cancellationDeal true) = none := by decide +kernel
theorem home_transfer_guards :
    guideAmount false (guideTransfer false) = some 5550000 ∧
    guideAmount true {guideTransfer true with on := ⟨1991,8,1⟩} = none ∧
    Procedure.mobile.trigger historicalHomeClaim ∧
    !Procedure.mobile.trigger {historicalHomeClaim with claimed := ⟨1983,1,1⟩} := by decide +kernel
theorem installation_and_use_change :
    residentialPeriodDate true (newManufacturedPurchase true) = some ⟨2026,4,1⟩ ∧
    residentialPeriodDate false (newManufacturedPurchase false) = some ⟨2026,3,31⟩ ∧
    GoodsLaw.residential true (newManufacturedPurchase true).home =
      some (.reduced 450000000 450000000 true true) := by decide +kernel
end TaxLaw.StateProcedureLaw
