import TaxLaw.SeizureForSale
namespace TaxLaw.StateProcedureLaw
open Lean CodeConstructionLaw
open California (Date)

inductive SaleAddress where
  | lastResidence | lastBusiness | otherLastAddress | unknown | other
  deriving Repr, DecidableEq, ToJson, FromJson
inductive PostingMethod where
  | personal | prepaidUS | prepaidRegisteredUS | otherAddressedEnvelope | other
  deriving Repr, DecidableEq, ToJson, FromJson
structure SaleService where
  day : Date
  method : PostingMethod
  address : SaleAddress
  inCalifornia : Bool
  matchesAgencyRecordsIfAny : Bool
  deriving Repr, ToJson, FromJson
def needRegisteredPost (basis : String) :=
  ["43431","45551","46441","50128","55181"].contains basis
def saleServiceMethod (basis : String) (x : PropertyTaking) (debtor : Bool) (s : SaleService) : Bool :=
  let usMail := s.method == .prepaidUS || s.method == .prepaidRegisteredUS
  let ordinary := s.address == .lastResidence || s.address == .lastBusiness
  if basis == "19262" then
    usMail && (if debtor then s.address == .lastBusiness && s.inCalifornia else s.address == .lastResidence)
  else if x.privateVehicleSale then usMail && ordinary
  else if s.method == .personal then true
  else
    let useTax := basis == "6796" && !x.salesTax
    let expanded := useTax || basis == "11511" || basis == "38551"
    let addressed := (s.inCalifornia || useTax) && (ordinary || (expanded && s.address == .otherLastAddress))
    addressed && (if needRegisteredPost basis then s.matchesAgencyRecordsIfAny && s.method == .prepaidRegisteredUS
                  else usMail || (basis == "32371" && s.method == .otherAddressedEnvelope))
def daysInAdvance (basis : String) (privateVehicle : Bool) :=
  if privateVehicle || basis == "19262" then 10 else 20

-- Government Code §6063. The first day counts toward the 21-day
-- period. Five full intervening days require a gap of at least six.
structure Publication6063 where
  first : Date
  second : Date
  third : Date
  publishedAtLeastWeekly : Bool
  inThreeSuccessiveWeeks : Bool
  deriving Repr, ToJson, FromJson
def completedPublication (p : Publication6063) (sale : Date) :=
  let afterNotice := California.Statute.plusDays 21 p.first
  p.publishedAtLeastWeekly && p.inThreeSuccessiveWeeks &&
    [p.first,p.second,p.third,sale].all Date.valid &&
    (California.Statute.plusDays 6 p.first).stamp ≤ p.second.stamp &&
    (California.Statute.plusDays 6 p.second).stamp ≤ p.third.stamp &&
    p.third.stamp < afterNotice.stamp && afterNotice.stamp ≤ sale.stamp
structure PublicSaleNotice where
  taking : PropertyTaking
  plannedDay : Date
  toDebtor : SaleService
  toAllRecordInterests : List SaleService
  written : Bool
  timeAndPlace : Bool
  descriptionAndDebtorName : Bool
  itemizedAmountsStated : Bool
  statedCents : Nat
  payOrSellAsNoticedWarning : Bool
  payWithinTenDaysOrSellPrivatelyWarning : Bool
  newspaperGeneralCirculation : Bool
  paperPublishedInCityWithProperty : Bool
  paperPublishedInCountyWithProperty : Bool
  anyPartSituatedInCity : Bool
  schedule6063 : Option Publication6063
  publicPostingInSaleCityOrCountyIfOutside : Bool
  conspicuousPostingOnProperty : Bool
  -- The FTB rule uses the county of sale and has a no-newspaper fallback.
  newspaperAvailableInSaleCounty : Bool
  paperPublishedInSaleCounty : Bool
  publicationDaysBeforeSale : Nat
  countyPublicPlacesPostedForTenDays : Nat
  deriving Repr, ToJson, FromJson
def advanceGiven (basis : String) (q : PublicSaleNotice) :=
  let gap := daysInAdvance basis q.taking.privateVehicleSale
  q.plannedDay.valid && (q.toDebtor :: q.toAllRecordInterests).all (fun s =>
    s.day.valid && (California.Statute.plusDays gap s.day).stamp ≤ q.plannedDay.stamp)
def serviceToAll (basis : String) (q : PublicSaleNotice) :=
  saleServiceMethod basis q.taking true q.toDebtor &&
    q.toAllRecordInterests.all (saleServiceMethod basis q.taking false)
def publicationComplete (basis : String) (q : PublicSaleNotice) :=
  if q.taking.privateVehicleSale then true
  else if basis == "19262" then
    if q.newspaperAvailableInSaleCounty then q.newspaperGeneralCirculation &&
      q.paperPublishedInSaleCounty && q.publicationDaysBeforeSale ≥ 10
    else q.countyPublicPlacesPostedForTenDays ≥ 3
  else q.newspaperGeneralCirculation &&
    (if q.anyPartSituatedInCity then q.paperPublishedInCityWithProperty else q.paperPublishedInCountyWithProperty) &&
    q.schedule6063.any (fun p => completedPublication p q.plannedDay)
def contentsComplete (basis : String) (q : PublicSaleNotice) :=
  q.written && q.descriptionAndDebtorName && q.itemizedAmountsStated &&
    q.statedCents == propertyValueDue basis q.taking &&
    (if q.taking.privateVehicleSale then q.payWithinTenDaysOrSellPrivatelyWarning
     else q.timeAndPlace && q.payOrSellAsNoticedWarning)
def completeAuctionNotice (basis : String) (q : PublicSaleNotice) :=
  let separatePosts := basis != "19262" && !q.taking.privateVehicleSale
  advanceGiven basis q && serviceToAll basis q && publicationComplete basis q && contentsComplete basis q &&
    (!separatePosts || (q.publicPostingInSaleCityOrCountyIfOutside && q.conspicuousPostingOnProperty))
def noticeForSaleRows (src basis : String) (privateLot : Bool) (q : PublicSaleNotice) : Plan Effect :=
  let applies := privateLot == q.taking.privateVehicleSale
  let check (ok : Bool) (requirement : String) := [
     clause (applies && ok) False (Effect.instruction requirement),
     clause (applies && !ok) False (.review requirement)]
  let gap := daysInAdvance basis privateLot
  let timing := [clause applies False (Effect.days gap)] ++
    check (advanceGiven basis q) "Give advance notice to the debtor and every holder of a recorded interest."
  let service := check (serviceToAll basis q) "Verify the authorized delivery method and address for each recipient."
  let advert := if privateLot then [] else check (publicationComplete basis q)
    (if basis == "19262" then "Publish for ten days in the sale county, or post in three public places for ten days if no such paper."
     else "Use a §6063 newspaper of general circulation published in the city of the property, or county if outside a city.")
  let publicSite := check q.publicPostingInSaleCityOrCountyIfOutside "Post in a public place in the sale city, or county if outside a city."
  let onProperty := check q.conspicuousPostingOnProperty "Post conspicuously on the property."
  let contents := [clause applies False (Effect.cents (propertyValueDue basis q.taking))] ++
    check (contentsComplete basis q)
      (if privateLot then "Describe and identify the vehicle, debtor and amounts. Warn of private sale unless paid within ten days."
       else "Include the time, place, property description, debtor, required amounts and warning of sale unless paid by the stated time.")
  let intro := timing ++ service ++ advert
  ⟨src,if privateLot then [intro ++ contents]
       else if basis == "19262" then [takingClauses basis false q.taking ++ intro ++ contents,
         [clause q.taking.sectionLiability False (.instruction "Include Article 7 liabilities and their interest as tax."),
          clause q.taking.sectionLiability False (.cents q.taking.additionalArticle7Cents),
          clause (q.taking.sectionLiability && q.taking.ftbAction.isNone) False (.review "Check the collection action period under §19371.")]]
       else if src == "30356" then [intro,publicSite,onProperty ++ contents]
       else if src == "55182" then [timing,service ++ advert,directRow applies "Post both notices.",publicSite,onProperty,contents]
       else [intro,publicSite,onProperty,contents]⟩

def threeNotices : Publication6063 :=
  ⟨⟨2025,5,2⟩,⟨2025,5,9⟩,⟨2025,5,16⟩,true,true⟩
def truckAnnouncement : PublicSaleNotice :=
  ⟨singleTruck,⟨2025,5,23⟩,⟨⟨2025,5,3⟩,.prepaidRegisteredUS,.lastBusiness,true,true⟩,[],
    true,true,true,true,1140,true,true,true,true,true,true,some threeNotices,true,true,true,true,10,3⟩
theorem advertising_and_proceeds_differ :
    completedPublication threeNotices ⟨2025,5,22⟩ = false ∧
    completeAuctionNotice "43431" truckAnnouncement ∧
    completeAuctionNotice "50128" truckAnnouncement = false ∧
    completeAuctionNotice "50128" {truckAnnouncement with statedCents := 1070} ∧
    completeAuctionNotice "43431" {truckAnnouncement with toDebtor := {truckAnnouncement.toDebtor with method := .prepaidUS}} = false :=
    by decide +kernel
end TaxLaw.StateProcedureLaw
