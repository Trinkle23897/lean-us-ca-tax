import TaxLaw.AdvertisingTaxSales
namespace TaxLaw.StateProcedureLaw
open CodeConstructionLaw Lean
open California (Date)

structure SaleClaim where
  toAgency : Agency
  interestOrLienInProperty : Bool
  filed : Date
  beforeSaleOnSameDay : Bool
  deriving Repr, ToJson, FromJson
structure CompletedAuction where
  announcement : PublicSaleNotice
  seller : Agency
  throughAuthorizedAgent : Bool
  heldAsAnnounced : Bool
  independentLegalBar : Bool
  dischargedByAnnouncedDeadlineCents : Nat
  sold : Bool
  instrumentDelivered : Bool
  unsoldPortion : Bool
  proceedsCents : Nat
  -- All arrears named in the governing surplus clause, not just the
  -- lot's seizure amount. The tax component in §32374 is license tax.
  allAmountsOutstandingToState : ExciseSecurity.Amounts
  allCostsDueCents : Nat
  claims : List SaleClaim
  receiptAvailable : Bool
  deriving Repr, ToJson, FromJson
def maySellAnnounced (basis : String) (q : CompletedAuction) :=
  let x := q.announcement
  let collected := (coveredPropertyAmount basis x.taking).getD 0
  let privateLot := x.taking.privateVehicleSale
  q.seller == saleAgency basis &&
    (!q.throughAuthorizedAgent || (basis == "19262" || !directSeizureOnly basis)) &&
    completeAuctionNotice basis x && x.taking.day.stamp ≤ x.plannedDay.stamp &&
    (privateLot || propertyClock basis {x.taking with day := x.plannedDay}) &&
    !q.independentLegalBar && q.dischargedByAnnouncedDeadlineCents < collected &&
    q.dischargedByAnnouncedDeadlineCents < propertyValueDue basis x.taking
def lawfulAuction (basis : String) (q : CompletedAuction) := q.heldAsAnnounced && maySellAnnounced basis q
def saleRevenueDue (basis : String) (q : CompletedAuction) :=
  let a := q.allAmountsOutstandingToState
  let includeInterest := interestCollectedBySale basis || basis == "50128"
  a.tax+a.penalty+q.allCostsDueCents+(if includeInterest then a.interest else 0)
def unappliedProceeds (basis : String) (q : CompletedAuction) :=
  q.proceedsCents - saleRevenueDue basis q
def claimantBeforeSale (basis : String) (day : Date) (c : SaleClaim) :=
  c.toAgency == saleAgency basis && c.interestOrLienInProperty && c.filed.valid &&
   (c.filed.stamp < day.stamp || (c.filed == day && c.beforeSaleOnSameDay))
def requireSurplusDecision (basis : String) (q : CompletedAuction) :=
  basis != "7891" && q.claims.any (claimantBeforeSale basis q.announcement.plannedDay)
def whenMissingReceipt (basis : String) : String :=
  if basis == "7891" then "Deposit in an unclaimed property account in trust to the order of supplier, heirs, successors or assigns."
  else if basis == "19262" then
    "Deposit with Treasurer for owner to order of taxpayer, trust or estate, reorganized, merged or consolidated corporate successor, or stockholders on dissolution."
  else if basis == "11511" then
    "Deposit with Treasurer as trustee for the owner to order of obligor, heirs, successors or assigns."
  else if basis == "60461" || basis == "30355" then
    "Deposit with Controller as trustee for the taxpayer, heirs, successors or assigns."
  else "Deposit with Controller as trustee subject to the order of the debtor, heirs, successors or assigns."
def dispositionOfLotRows (src basis : String) (titleStage : Bool) (q : CompletedAuction) : Plan Effect :=
  let approved := lawfulAuction basis q
  let transfer := approved && q.sold
  let instrument := Merchants.instrument (q.announcement.taking.kind == .realProperty)
  let issue := if ["7891","30355","60461","9011"].contains basis then
     agencyName (saleAgency basis) ++ " or authorized agent" else agencyName (saleAgency basis)
  let vest := if directSeizureOnly basis && basis != "19262" then "Purchaser takes the debtor's interest or title."
      else if basis == "46441" then "Title vests subject to the CCP right of redemption."
      else "Title vests in the purchaser."
  let title := [
     clause (q.heldAsAnnounced && !approved) False
       (Effect.review "Check authority, remaining amount, notices, time limits, procedure and independent sale restrictions."),
     clause transfer False (.instruction (issue ++ " shall deliver a " ++ instrument ++ " to the purchaser.")),
     clause (transfer && q.instrumentDelivered) False (.instruction vest),
     clause (approved && q.unsoldPortion) False (.instruction "Unsold property may remain at the sale site at the liable person's risk.")]
  let amount := unappliedProceeds basis q
  let proceeds := transfer && amount > 0
  let court := requireSurplusDecision basis q
  let surplus := [
     clause proceeds False (Effect.cents amount),
     clause (proceeds && !court && q.receiptAvailable) False (.instruction "Return excess to the liable person and obtain a receipt."),
     clause (proceeds && court) False (.instruction
       (if basis == "32371" then "Withhold excess pending a competent court's determination of rights to the property."
        else "Withhold excess pending a competent court's determination of rights to the surplus."))]
  let trust := directRow (proceeds && !court && !q.receiptAvailable) (whenMissingReceipt basis)
  ⟨src,if src == "19263" then [title ++ surplus,trust] else
     if src == "7894" then [directRow approved "Controller may bid at this sale."]
     else if titleStage then [title] else [surplus ++ trust]⟩

def saleOfTruck : CompletedAuction :=
  ⟨truckAnnouncement,.board,false,true,false,0,true,true,true,1800,singleTruck.amounts,60,
    [⟨.board,true,⟨2025,5,23⟩,true⟩],false⟩
def ftbAnnouncement : PublicSaleNotice :=
  let action : FranchiseSuit := ⟨agedSuit,"10",⟨2024,4,3⟩,⟨2024,4,3⟩,none⟩
  {truckAnnouncement with taking := {singleTruck with bureau := .franchiseBoard, ftbAction := some action}}
theorem storage_surplus_interest :
    lawfulAuction "50128" {saleOfTruck with announcement := {truckAnnouncement with statedCents := 1070}} ∧
    unappliedProceeds "50128" saleOfTruck = 660 ∧
    unappliedProceeds "46441" saleOfTruck = 730 ∧
    requireSurplusDecision "46441" saleOfTruck ∧
    requireSurplusDecision "7891" {saleOfTruck with claims := [⟨.controller,true,⟨2025,5,20⟩,false⟩]} = false :=
  by decide +kernel
theorem franchise_personalty_and_advertising :
    let f := {ftbAnnouncement with newspaperAvailableInSaleCounty := false}
    lawfulAuction "19262" {saleOfTruck with announcement := f, seller := .franchiseBoard} ∧
    !completeAuctionNotice "19262" {f with countyPublicPlacesPostedForTenDays := 2} ∧
    (coveredPropertyAmount "19262" {f.taking with kind := .realProperty}).isNone :=
  by decide +kernel
theorem surplus_reconciles (basis : String) (q : CompletedAuction)
    (h : saleRevenueDue basis q ≤ q.proceedsCents) :
    saleRevenueDue basis q + unappliedProceeds basis q = q.proceedsCents := by
  unfold unappliedProceeds
  omega
end TaxLaw.StateProcedureLaw
