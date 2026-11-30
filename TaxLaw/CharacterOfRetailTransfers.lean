import TaxLaw.DigitalProductElements
import TaxLaw.SpecialMerchandise
import TaxLaw.DispositionOfGoods

namespace TaxLaw.StateProcedureLaw
open Lean CodeConstructionLaw
open California (Date)

inductive ConveyanceKind where
  | exchange | consumerWork | club | food | security | specialOrder | hire
  deriving DecidableEq
def conveyanceKind : Leases.Event → ConveyanceKind
  | .titleExchangeBarter | .possession _ => .exchange
  | .workForConsumerWithSuppliedMaterials .. => .consumerWork
  | .clubOrFraternalProvision => .club
  | .foodDrink => .food
  | .titleRetainedForPrice => .security
  | .specialOrderOrPublication => .specialOrder
  | .lease _ => .hire
def statutoryMovement (purchase later : Bool) (p : GoodsLaw.Access) : Option Bool :=
  if later then GoodsLaw.afterExpansion (.transfer purchase) p
  else if withinProgram ⟨1987,9,21⟩ ⟨2026,12,31⟩ p.date then some (GoodsLaw.definition purchase p.physical) else none
def movementRows (src : String) (purchase later : Bool) (p : GoodsLaw.Access) : Plan RegionalEffect :=
  let outcome := statutoryMovement purchase later p
  let tpp := if later then GoodsLaw.digitalSenses p else GoodsLaw.tangible p.physical.property
  let goods := tpp && outcome.isSome && p.physical.consideration
  let via := fun kind => regionalRow (goods && p.physical.statutoryGrounds.any
    (fun k => conveyanceKind k == kind && Leases.includesBy purchase ⟨true,k⟩))
  let rental := fun (test : Leases.Rental → Bool) =>
    regionalRow (goods && p.physical.statutoryGrounds.any (fun k => match k with
      | .lease r => test r | _ => false))
  let initial := [
    regionalRow (outcome == some true) (if purchase then "Purchase under §6010." else "Sale under §6006.") ++
      seek outcome.isNone "Verify operative date of definition.",
    via .exchange "Title, exchange, barter or agency-approved substitute possession.",
    via .consumerWork (if purchase then "Customer-materials work outside state or with resale certificate."
      else "Production, fabrication, processing, printing or imprinting using customer materials.")]
  let services := if purchase then [] else [
    via .club "Club or fraternal supply for consideration.",via .food "Furnishing, preparing or serving food or drink."]
  let common := [
    via .security "Title retained as security for price.",via .specialOrder "Special-order output or publication.",
    via .hire "Lease for consideration included.",
    rental (fun r => r.goods == .motionPicture && !r.privateVideoCassetteTapeDiscWithoutRights) "Motion picture rental excepted.",
    rental (fun r => r.goods == .linen true) "Recurring laundering or cleaning essential.",
    rental (fun r => r.goods == .furnishings true) "Furnishings with living quarters.",
    rental (fun r => match r.goods with | .transport .. => Leases.exceptType r.goods | _ => false)
      "Transportation equipment used for persons or property.",
    rental (fun r => !r.privateVideoCassetteTapeDiscWithoutRights && Leases.acquisitionTax r)
      "Tax paid on acquisition and substantially same form.",
    rental (fun r => r.predecessor == .transfer6006point5b) "Section 6006.5(b) predecessor.",
    rental (fun r => r.predecessor == .byWillOrSuccession) "Predecessor by will or succession.",
    rental (fun r => match r.goods with | .mobilehome .. => Leases.exceptType r.goods | _ => false)
      "Qualifying mobilehome rental exception.",
    rental (·.privateVideoCassetteTapeDiscWithoutRights) "Disable movie, acquisition-tax and §6094.1 exceptions for private video rentals without rights."]
  let digital := GoodsLaw.inEdition true p.date && Shops.digital p.program && p.program.qualifyingTransferOrRightForConsideration
  let expanded := if !later then [] else [
    regionalRow (digital && p.program.access.carriedOnPhysicalStorage && p.titlePossessionExchangeOrBarterOfMedia)
      "Digital product conveyed on tangible media.",
    regionalRow (digital && (GoodsLaw.electronic p.program || GoodsLaw.accessed p.program) && p.permanentOrTemporaryTransferOfRightToUse)
      "Paid permanent or temporary right to electronically transferred or remotely accessed product.",
    startsOn true ⟨2027,1,1⟩]
  ⟨src,initial ++ services ++ common ++ expanded⟩
def printerOrder : GoodsLaw.Access :=
  {licensedCode with
    date := ⟨2026,12,31⟩,
    physical := ⟨⟨true,[.seen]⟩,true,[.workForConsumerWithSuppliedMaterials false false]⟩}
def occasionalRows (src : String) (p : Leases.Occasional) : Plan RegionalEffect :=
  ⟨src,[regionalRow (Leases.occasional p) "Occasional sale.",
    regionalRow (Leases.isolated p) "Outside permit activity and qualifying series including hypothetical in-state activities.",
    regionalRow (p.inActivityAndTransfer.any Transport.intact) "Substantially all activity property with substantially similar ultimate ownership through entity interests.",
    regionalRow (p.producerOfHaySellingOtherProperty && !p.seriesWouldRequirePermitWithoutHay) "Hay producer's other property outside independent permit series."]⟩

def counterfeitRows (src : String) (p : GoodsLaw.DispositionFacts) : Plan RegionalEffect :=
  let purchase := src == "6009.2"
  let valid := GoodsLaw.possible p && p.day.year ≥ 2016
  let row := fun b => regionalRow (valid && b)
  let convicted := GoodsLaw.proved purchase p
  let retail := GoodsLaw.retail p
  let delivery := retail && p.deliveryToConsumerOrForRedeliveryByOwnerFormerOwnerFactorOrAgent && p.sellingRetailerNotEngagedHere
  let forced := row (GoodsLaw.enhanced purchase p)
    (if purchase then "Include in storage and use even if for resale." else "Sale at retail even if for resale.")
  let status := row convicted.isSome "Qualifying counterfeiting conviction on or after transaction date."
  let limit := row (GoodsLaw.proved false p).isNone
    "For these provisions, Business and Professions Code §§17200 and 17500 and Civil Code §1750 regimes apply only to convicted seller."
  let deadline := row convicted.isSome "Mail deficiency notice by statutory date." ++
    dueOn (valid && convicted.isSome) (Shops.deficiencyDay (convicted.getD p.day))
  let label := p.claims.onGoodsOrConnected
  let marks := [row (label == .mark2320) "Counterfeit mark under 18 USC §2320.",
    row (label == .counterfeit2318) "Counterfeit label under 18 USC §2318.",
    row (label == .illicit2318) "Illicit label under 18 USC §2318."]
  let check := seek (!valid) "Check dates and applicable edition."
  if purchase then ⟨src,[forced ++ check,status,limit] ++ marks ++ [deadline]⟩
  else ⟨src,[row retail "Sale at retail." ++ check,
    row delivery "Delivering person deemed retailer. Include retail selling price." ++ regionalAmount (valid && delivery) p.consumerPrice,
    forced,row true "Definitions and enforcement limits.",status] ++ marks ++ [limit,deadline]⟩
def sameDayLabel : GoodsLaw.DispositionFacts :=
  ⟨⟨2025,5,14⟩,true,true,true,12000,true,false,⟨.mark2320,some ⟨2025,5,14⟩,some ⟨2025,6,15⟩⟩,
   ⟨.forLaterTransportSolelyOutside,true,false,false,false,true,false⟩⟩

structure RetailBusiness where
  business : GoodsLaw.Occupation
  digital : Option GoodsLaw.Access
  makesRetail : Bool
  auctionRetail : Bool
  directOrAuctionSalesForUse : Bool
  coveredMeetingWithClaimedHorse : Bool
  operatorOrSourceOfSellingRepresentative : Bool
  boardFindsDesignationNecessary : Bool
  designationMade : Bool
  newspaperCarrier : Bool
  consumerPrice : Nat
  deriving Repr, ToJson, FromJson
def retailPersonalty (p : RetailBusiness) :=
  GoodsLaw.tangible p.business.object || p.digital.any (fun a => GoodsLaw.afterExpansion .tangible a == some true)
def taxableRetailKind (p : RetailBusiness) := retailPersonalty p && p.business.kindWouldBeIncludedIfRetailed
def marketSeller (p : RetailBusiness) := GoodsLaw.business p.business && p.business.sells && taxableRetailKind p
def designationAllowed (p : RetailBusiness) :=
  !p.newspaperCarrier && retailPersonalty p && p.operatorOrSourceOfSellingRepresentative && p.boardFindsDesignationNecessary
def retailerBusiness (p : RetailBusiness) : Shops.Seller :=
  ⟨marketSeller p && p.makesRetail,GoodsLaw.business p.business && retailPersonalty p && (p.auctionRetail || p.directOrAuctionSalesForUse),
    p.coveredMeetingWithClaimedHorse,designationAllowed p && p.designationMade,p.newspaperCarrier,p.consumerPrice⟩
def retailActorRows (src : String) (p : RetailBusiness) : Plan RegionalEffect :=
  let s := retailerBusiness p
  let identity := GoodsLaw.sellerOrder s
  let ordinary := identity == .sellerAuctioneerOrRaceOrganizer
  let row := regionalRow
  if src == "6014" then ⟨src,[row (marketSeller p) "Seller.",
    row (taxableRetailKind p) "Taxable kind regardless of actual retail disposition or suitability."]⟩
  else ⟨src,[row (identity != .noRetailerHere) "A retailer is identified.",
    row (ordinary && (s.sellerMakingRetail || (s.auctionRetailOrBusinessSalesForUse && p.auctionRetail))) "Seller or retail auctioneer.",
    row (ordinary && s.auctionRetailOrBusinessSalesForUse && p.directOrAuctionSalesForUse) "Business seller or auctioneer for use.",
    row (ordinary && s.raceMeetingForClaimedHorse) "Race-meeting operator for claimed horse.",
    row (designationAllowed p) "Board may designate agents and principal even for own-account sales." ++
      row (identity == .designatedPrincipal) "Board regards principal as retailer.",
    row s.carrierForNewspaper "Publisher or distributor liable instead of carrier on carrier price." ++ regionalAmount s.carrierForNewspaper p.consumerPrice]⟩
def magazineSales : RetailBusiness :=
  ⟨⟨.individual,true,true,true,⟨true,[.touched]⟩,true,false⟩,none,true,false,false,false,true,true,false,false,800⟩
def exchangeVendingRows (src : String) (p : GoodsLaw.Vending) : Plan RegionalEffect :=
  let base := GoodsLaw.armed p
  ⟨src,[regionalRow base.isSome "Sales tax on operator receipts, subject to military exchange exception." ++
      regionalAmount base.isSome (base.getD 0),
    regionalRow (p.ownsOrPossesses && p.controlsAndHasAccess && p.paidAtLeastInPartOnReceipts) "Vending machine operator."]⟩
theorem paid_access_and_processing :
    statutoryMovement false false printerOrder = some true ∧
    statutoryMovement true false printerOrder = some false ∧
    statutoryMovement false true licensedCode = some true ∧
    statutoryMovement true false licensedCode = none := by decide +kernel
theorem conviction_and_carrier_priorities :
    GoodsLaw.retail sameDayLabel ∧ GoodsLaw.storing sameDayLabel ∧
    Shops.deficiencyDay sameDayLabel.day = ⟨2026,6,30⟩ ∧
    GoodsLaw.sellerOrder (retailerBusiness {magazineSales with designationMade := true, newspaperCarrier := true}) =
       .publisherOrDistributorNotCarrier 800 := by decide +kernel
end TaxLaw.StateProcedureLaw
