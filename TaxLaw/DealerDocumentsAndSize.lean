import TaxLaw.MarketEntries
import TaxLaw.DrawbackClaims

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (Resolution resolve permits prescribed_effect)

structure LiquorSale where
  sellsOrOffers : Bool
  toDealer : Bool
  samePurchaserTimeGallons : Nat
  provenNondealer : Bool := false
  beerOnly : Bool := false
  spirits : Bool := true
  exemptRetailOccasionOnly : Bool := false
  qualifyingPublicTraceRecords : Bool := false
  publicTranscriptsRequested : Bool := false
  extractWaived : Bool := false
  dispositionRecordOrdered : Bool := false
  receiptsBook : Bool := false
  allInvoicesBills : Bool := false
  duringBusinessHours : Bool := false
  industrial : Bool := false
  taxPaidOrDetermined : Bool := false
  treasuryPackagingApproval : Bool := false
  sizeMilliGallons : Nat := 1000
  outerCase : Bool := false
  purchaseForResale : Bool := false
  recordkeepingWholesaler : Bool := false
  retailerSource : Bool := false
  otherPurchaseException : Bool := false
  unauthorizedContentsOrPossession : Bool := false
  reusePermitted : Bool := false
  emptiedBearingMark : Bool := false
  disposalInformationRequired : Bool := false
  deriving Repr, ToJson, FromJson
structure DealerObligations where
  presumptive : Bool
  wholesale : Bool
  limited : Bool
  retail : Bool
  dailySpiritsRecord : Bool
  receiptRecords : Bool
  prohibitedPurchase : Bool
  authorizedIndustrialPackage : Bool
  container5206 : Bool
  container5301 : Bool
  closureOnRemoval : Bool
  deriving Repr, DecidableEq, ToJson
def dealerTerms (x : LiquorSale) : DealerObligations :=
  let large := x.sellsOrOffers && x.samePurchaserTimeGallons ≥ 20 && !x.provenNondealer
  let wholesale := large || (x.sellsOrOffers && x.toDealer)
  let limited := x.sellsOrOffers && x.exemptRetailOccasionOnly
  let retail := x.sellsOrOffers && !x.toDealer && !limited && !large
  let daily := wholesale && x.spirits && !x.qualifyingPublicTraceRecords
  let buy := x.sellsOrOffers && x.spirits && x.purchaseForResale && !x.recordkeepingWholesaler &&
    !(limited && x.retailerSource) && !x.otherPurchaseException
  let bulk := x.sizeMilliGallons > 1000
  let atMostFive := x.sizeMilliGallons ≤ 5000
  let package := x.sellsOrOffers && x.spirits && x.industrial && x.taxPaidOrDetermined &&
    x.treasuryPackagingApproval && bulk && atMostFive
  ⟨large,wholesale,limited,retail,daily,(wholesale && !x.qualifyingPublicTraceRecords) || retail,
    buy,package,x.spirits && (x.industrial || bulk || x.outerCase),
    x.spirits && !x.industrial && atMostFive,x.spirits && !bulk && !x.outerCase && x.taxPaidOrDetermined⟩
def validDealer (x : LiquorSale) : Option DealerObligations :=
  if (x.beerOnly && x.spirits) || (x.toDealer && x.provenNondealer) then none else some (dealerTerms x)
def volumeDealer : LiquorSale :=
  {sellsOrOffers := true, toDealer := false,samePurchaserTimeGallons := 20}
theorem rebuttable_bulk_presumption :
    (dealerTerms volumeDealer).wholesale ∧ (dealerTerms {volumeDealer with provenNondealer := true}).retail :=
  by decide +kernel

def wholesaleBooksRows (x : LiquorSale) : TradeRows :=
  let v := dealerTerms x
  let dealer := traceIf x.sellsOrOffers "Dealer"
  let good := DrinkTaxes.receiptRecords x.receiptsBook x.allInvoicesBills
  let book (b : Bool) := traceIf (b && v.receiptRecords) (if good then "Evidence supplied" else "Book or bills required")

  [[traceIf v.dailySpiritsRecord "Daily receipts, dispositions and summaries", traceIf (v.dailySpiritsRecord && !x.extractWaived) "Copies or extracts"],
   [book v.wholesale],
   [traceIf (x.qualifyingPublicTraceRecords && x.publicTranscriptsRequested) "Furnish on request"],
   [traceIf (v.wholesale && !x.beerOnly) "Wholesale liquor dealer"],
   [traceIf (v.wholesale && !x.beerOnly) "Wholesale liquor dealer"],
   [traceIf (v.wholesale && x.beerOnly) "Wholesale beer dealer"],
   [dealer],
   [traceIf v.presumptive "Presumed wholesale dealer"],
   [checkIf true "5207"],
   [checkIf true "5603"],
   [checkIf true "5123"]]

def retailBooksRows (x : LiquorSale) : TradeRows :=
  let v := dealerTerms x
  let dealer := traceIf x.sellsOrOffers "Dealer"
  let good := DrinkTaxes.receiptRecords x.receiptsBook x.allInvoicesBills
  let book (b : Bool) := traceIf (b && v.receiptRecords) (if good then "Evidence supplied" else "Book or bills required")

  [[book v.retail],
   [traceIf (v.retail && x.dispositionRecordOrdered) "Disposition record"],
   [traceIf (v.retail && !x.beerOnly) "Retail liquor dealer"],
   [traceIf (v.retail && !x.beerOnly) "Retail liquor dealer"],
   [traceIf (v.retail && x.beerOnly) "Retail beer dealer"],
   [traceIf v.limited "Limited retail dealer"],
   [dealer],
   [checkIf true "5123"]]

def preserveRecordsRows (x : LiquorSale) : TradeRows :=
  let v := dealerTerms x

  [[traceIf v.receiptRecords "Preserve for inspection"],
   [traceIf (x.sellsOrOffers && x.duringBusinessHours) "Inspection including storage"]]

def industrialPackageRows (x : LiquorSale) : TradeRows :=
  let v := dealerTerms x

  [[traceIf v.authorizedIndustrialPackage "Industrial packaging authorized"],
   [checkIf true "5206"]]

def sourceRestrictionRows (x : LiquorSale) : TradeRows :=
  let v := dealerTerms x

  [[traceIf v.prohibitedPurchase "Unauthorized source"],
   [traceIf (v.limited && x.retailerSource) "Retail sourcing permitted"],
   [checkIf v.prohibitedPurchase "5687 and 7302"]]

def containerMarkRows (x : LiquorSale) : TradeRows :=
  let v := dealerTerms x

  List.flatten
    [List.replicate 3 [traceIf v.container5206 "Approved containers, fills and markings"],
     [[traceIf (v.container5206 && x.emptiedBearingMark) "Cancel prescribed marks"],
      [traceIf v.container5206 "Approved containers, fills and markings"],
      [checkIf true "5301"],
      [checkIf true "105(e) of the Federal Alcohol Administration Act ( 27 U.S.C. 205(e) )"],
      [checkIf true "5204(c)"],
      [checkIf true "5604 and 5613"]]]

def saleContainerRows (x : LiquorSale) : TradeRows :=
  let v := dealerTerms x

  List.flatten
    [List.replicate 4 [traceIf v.container5301 "Additional regulatory controls and inspection"],
     [[traceIf x.disposalInformationRequired "Report disposition"]],
     List.replicate 5 [traceIf (x.spirits && x.sellsOrOffers && x.unauthorizedContentsOrPossession) "Unauthorized contents or possession prohibited"],
     [[traceIf x.reusePermitted "Authorized reuse only"],
      [traceIf v.closureOnRemoval "Statutory closure required"],
      [checkIf true "5606"]]]

def dealerRecordsCalcRule (k : String) (x : LiquorSale) : Option (Resolution DealerObligations) := do
  guard (["US:5121","US:5122","US:5123","US:5131","US:5132","US:5206","US:5301"].contains k)
  let r ← validDealer x
  return .onlyWhen true r r

theorem dealerRecordsCalc_exact (k : String) (x : LiquorSale) (r : DealerObligations) :
    resolve (dealerRecordsCalcRule k) x = some r ↔ permits (dealerRecordsCalcRule k) x r :=
  prescribed_effect _ _ _

inductive DealerRecordsQuestion where
  | wholesaleBooks (facts : LiquorSale)
  | retailBooks (facts : LiquorSale)
  | preserveRecords (facts : LiquorSale)
  | industrialPackage (facts : LiquorSale)
  | sourceRestriction (facts : LiquorSale)
  | containerMark (facts : LiquorSale)
  | saleContainer (facts : LiquorSale)
  deriving Repr, ToJson, FromJson

def dealerRecordsPlan : DealerRecordsQuestion → Plan TradeEffect
  | .wholesaleBooks x => ⟨"US:5121",wholesaleBooksRows x⟩
  | .retailBooks x => ⟨"US:5122",retailBooksRows x⟩
  | .preserveRecords x => ⟨"US:5123",preserveRecordsRows x⟩
  | .industrialPackage x => ⟨"US:5131",industrialPackageRows x⟩
  | .sourceRestriction x => ⟨"US:5132",sourceRestrictionRows x⟩
  | .containerMark x => ⟨"US:5206",containerMarkRows x⟩
  | .saleContainer x => ⟨"US:5301",saleContainerRows x⟩

abbrev dealerRecordsRule := readPlan dealerRecordsPlan
theorem dealerRecords_cases (k : String) (x : DealerRecordsQuestion) (v : Judgments TradeEffect) :
    resolve (dealerRecordsRule k) x = some v ↔ permits (dealerRecordsRule k) x v :=
  prescribed_effect _ _ _

end TaxLaw.BusinessCreditsLaw
