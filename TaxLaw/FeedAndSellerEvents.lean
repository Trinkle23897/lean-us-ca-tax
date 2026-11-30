import TaxLaw.RetailPermitAdministration
import TaxLaw.IndustrialProducts

namespace TaxLaw.StateProcedureLaw
open Lean CodeConstructionLaw RetailTransactionsLaw
open California (Date)

def timedNotice (issued : Option Date) (byStamp : Option Nat) :=
  dueOn (issued.any Date.valid && byStamp.isSome) (scheduleDate (byStamp.getD 0)) ++
    seek (issued.any (fun d => !d.valid)) "Confirm notice date."
def showListingRows (src : String) (p : Permits.Event) : Plan RegionalEffect :=
  let a := organizer p
  let b := appliesToOperator p
  let fair := Permits.tradeFair p
  let row := regionalRow
  if src == "6073" then
    ⟨src,[row a.licensedOrNontaxableSellerEvidenceBeforeRenting
        "Before rental require written permit evidence or no taxable items or no permit needed statement.",
      row a.mayAskForDriversLicenseOnApprovedForm "May require driver license number on authorized or §6073.1 form.",
      row (b && a.deliverVendorListBy.isSome) "Submit seller names with permit numbers, otherwise addresses and driver license numbers." ++
        timedNotice p.writtenListDemand a.deliverVendorListBy ++ row a.retainRecordsUnder7053 "Retain §7053 records.",
      row (Permits.special p) "Swap meet, flea market or special event.",
      row b "Penalty ceiling for covered offenses." ++ regionalAmount b (100*a.penaltyCeilingDollars)]⟩
  else
    let requested := requestedAtTradeShow p
    ⟨src,[row (Permits.excluded p) "§6073 inapplicable.",
      row (p.barredByAllContracts && !p.actualSaleAtEvent) "Contracts bar sales and none made.",
      row (p.purelyEducationalOrInformational && !p.actualSaleAtEvent) "Exclusively educational or informational without sales.",
      row fair "Trade show exception.",row fair "Qualifying trade show.",
      row (!p.generalPublicAdmitted) "No public access.",row p.onlyOrdersFromSellersForResale "Only resale orders from §6014 sellers.",
      row p.exempt501cOperator "Exempt operator.",
      row requested "List soliciting agents and principals with names and addresses." ++
        timedNotice (some p.endDate) a.listAgentsAndPrincipalsBy,
      row requested "Penalty ceiling for willful reporting offenses." ++ regionalAmount requested (100*a.penaltyCeilingDollars)]⟩

def truckListingRows (src : String) (x : TruckSupply) : Plan RegionalEffect :=
  let a := caterer x
  let r := a.getD ⟨false,false,false,none,false,0,false⟩
  let row := regionalRow
  ⟨src,[row r.obtainEvidence "Obtain catering operator's §6067 permit evidence.",
    row r.submitPurchaserListBy.isSome "Provide names and permit numbers or addresses and telephone numbers." ++
      timedNotice x.sales.writtenListing r.submitPurchaserListBy,
    row r.promptlyNotifyIfMissing "Promptly notify board after 30 days from first purchase without permit proof.",
    row a.isSome "Penalty ceiling on failures to comply with written notices." ++ regionalAmount a.isSome (100*r.maximumPenaltyDollars),
    row r.mustReportAndPayAsRetailSale "Supplier reports and pays as a retail sale." ++
      row r.truckRemainsObligatedAsSeller "Truck operator retains seller obligations.",
    row r.agencyMayRelievePenalty "Board may relieve for reasonable cause beyond control, ordinary care and absence of willful neglect.",
    row a.isSome "To claim relief file factual statement under penalty of perjury."]⟩
def floristRows (src : String) (p : Permits.Flowers) : Plan RegionalEffect :=
  let a := flowers p
  let row := regionalRow
  ⟨src,[row (a.1 > 0) "Additional penalty." ++ regionalAmount (a.1 > 0) (100*a.1),
    row a.2 "Person operating each sales location must possess a permit copy.",
    row true "Florist definitions.",row (p.retailFlowerPlantOrSimilar && !p.growerOwnProducts) "Retail florist.",
    row a.2 "Mobile retail florist including transient sites."]⟩

structure FarmOutput where
  item : Products.FarmItem
  day : Date
  productsHumanFood : Bool
  productsForRegularSale : Bool
  deriving Repr, ToJson, FromJson
def farmGoodsExempt (p : FarmOutput) :=
  p.day.valid && Products.farmGrant p.productsHumanFood p.productsForRegularSale p.item &&
    (!(p.item matches .diseasePreventionAdministered) || p.day.year ≥ 1997)
def farmProductsRows (src : String) (p : FarmOutput) : Plan RegionalEffect :=
  let b := farmGoodsExempt p
  let row := fun c => regionalRow (b && c)
  ⟨src,[row true "Sales receipts and use exempt." ++ seek (!p.day.valid) "Verify date.",
    row (p.item matches .animal) "Food-producing animal life.",
    row (p.item matches .feed) "Qualifying feed.",row (p.item matches .seedsPlants) "Qualifying seed or plant.",
    row (p.item matches .fertilizerAppliedToLand) "Fertilizer applied for food or commercial output.",
    row (p.item matches .diseasePreventionAdministered) "Animal disease control or prevention drug including oxygen."]⟩
structure FeedMerchant where
  output : FarmOutput
  otherTaxable : Bool
  growsAndSellsHay : Bool
  solelyBeefFeedlotsOrDairies : Bool
  solelyFarmerCooperative : Bool
  deriving Repr, ToJson, FromJson
def feedCredential (p : FeedMerchant) : Permits.Feed :=
  ⟨(p.output.item matches .feed) && farmGoodsExempt p.output,p.otherTaxable,p.growsAndSellsHay,
    p.solelyBeefFeedlotsOrDairies,p.solelyFarmerCooperative⟩
def hayPermitRows (src : String) (p : FeedMerchant) : Plan RegionalEffect :=
  let x := feedCredential p
  let row := regionalRow
  ⟨src,[row (waivedForFeed x) "Seller permit waived." ++ seek (!p.output.day.valid) "Verify feed sale date.",
    row x.hayGrower "Grower selling hay. Additional distribution restriction applies.",
    row (x.hayGrower && x.onlyBeefFeedlotsOrDairies) "Exclusive beef feedlot or dairy outlet.",
    row (x.hayGrower && x.exclusivelyFarmerOwnedCoop) "Exclusive farmer-owned cooperative.",
    row (p.output.day.valid && x.hayGrower && !x.exempt6358b) "Nonexempt hay grower must obtain permit."]⟩
structure AgricultureFuel where
  organicGrownExpresslyForFuel : Bool
  agroForestryMunicipalOrManufacturingWaste : Bool
  industrialFuelReplacingOilGasOrCoal : Bool
  stillGasRefinedFromPurchasedCrude : Bool
  deriving Repr, ToJson, FromJson
def biomassRows (src : String) (p : AgricultureFuel) : Plan RegionalEffect :=
  let waste := p.agroForestryMunicipalOrManufacturingWaste && p.industrialFuelReplacingOilGasOrCoal
  let row := regionalRow
  ⟨src,[row (p.organicGrownExpresslyForFuel || waste) "Sales and use exempt.",
    row p.organicGrownExpresslyForFuel "Dedicated organic fuel.",row waste "Industrial waste fuel.",
    row p.stillGasRefinedFromPurchasedCrude "Use of still gas exempt."]⟩
def breedingStockRows (src : String) (p : Date × Bool × Bool) : Plan RegionalEffect :=
  let bred := p.2.1 && p.2.2
  let b := p.1.valid && p.1.stamp ≥ 20010901 && bred
  let row := regionalRow
  ⟨src,[row b "Partial sales and use exemption." ++ seek (!p.1.valid) "Verify transaction date.",
    row bred "Reproductive capacity and purchaser declaration of sole breeding intent.",
    row b "Retain local and district levies under Parts 1.5 and 1.6.",
    row b "Retain §§6051.2 and 6201.2 and Article XIII §35 levies.",startsOn true ⟨2001,9,1⟩]⟩
def dairyHay : FeedMerchant := ⟨⟨.feed,⟨2025,2,1⟩,true,false⟩,false,true,true,false⟩
theorem public_show_and_feed_outlet :
    (organizer (tradeMeet false)).listAgentsAndPrincipalsBy = some 20250424 ∧
    (organizer (tradeMeet true)).deliverVendorListBy = some 20250502 ∧
    (organizer {tradeMeet true with previousListDemandsThisYear := 3}).deliverVendorListBy = none ∧
    waivedForFeed (feedCredential dairyHay) = true ∧
    waivedForFeed (feedCredential {dairyHay with solelyBeefFeedlotsOrDairies := false}) = false := by decide +kernel
end TaxLaw.StateProcedureLaw
