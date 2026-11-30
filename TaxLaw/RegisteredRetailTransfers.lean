import TaxLaw.FactoryDwellingTransfers
import TaxLaw.WhereVehicleTaxIsDue
import TaxLaw.ResaleEquipmentAndAuctions
import TaxLaw.CountyDisasterAccounts

namespace TaxLaw.StateProcedureLaw
open Lean CodeConstructionLaw

inductive LicensedBidder where
  | dealerDismantler | autoRepair | scrapProcessor | authorizedElsewhere | other
  deriving Repr, DecidableEq, ToJson, FromJson
structure VehicleAuctionProof where
  auctionSale : Bool
  licensedDismantler : Bool
  asset : Transport.Asset
  salvage11515 : Bool
  certifiedClass : LicensedBidder
  timelyForm6093And6243 : Bool
  applicableLicenseOrRegistrationNumbers : Bool
  sellerPermitNumber : Bool
  noPermitNeededBecauseNoCASales : Bool
  adequateExplanationOnForm : Bool
  provedByBoardAlternative : Bool
  deriving Repr, ToJson, FromJson
def auctionProof (p : VehicleAuctionProof) : SalesAct.Auction :=
  ⟨p.auctionSale || p.licensedDismantler,Transport.land p.asset || p.salvage11515,p.certifiedClass != .other,
    p.timelyForm6093And6243,p.applicableLicenseOrRegistrationNumbers,
    if p.noPermitNeededBecauseNoCASales then p.adequateExplanationOnForm else p.sellerPermitNumber,
    p.provedByBoardAlternative⟩
def vehicleAuctionRows (src : String) (p : VehicleAuctionProof) : Plan RegionalEffect :=
  let q := auctionProof p
  let subject := RetailTransactionsLaw.specialAuction q
  let certificate := subject && SalesAct.accepts q
  let row := regionalRow
  ⟨src,[
    row subject "Presume retail sale." ++ row certificate "Resale certificate rebuts presumption.",
    row (subject && p.certifiedClass == .dealerDismantler) "California dealer or dismantler certification.",
    row (subject && (p.certifiedClass == .autoRepair || p.certifiedClass == .scrapProcessor)) "Auto repair or qualified scrap processor certification.",
    row (subject && p.certifiedClass == .authorizedElsewhere) "Equivalent dealer, dismantler, repairer or processor authorized elsewhere.",
    row (subject && p.certifiedClass == .other) "Seller must reject certificate.",
    row certificate "Timely prescribed form contains requisite numbers or sufficient explanation for absence of permit.",
    row (subject && !certificate) "Board alternatives available if lacking timely qualifying certificate." ++
      row (subject && !certificate && q.alternativeRebuttalUnderBoardRules) "Rebutted under alternative method.",
    row q.auctionOrLicensedDismantler "Auction seller or licensed dismantler is a qualified person."]⟩
def salvageProof : VehicleAuctionProof :=
  ⟨true,false,.other,true,.authorizedElsewhere,true,true,false,true,true,false⟩

def watercraftRows (src : String) (p : Transport.Watercraft) : Plan RegionalEffect :=
  let answer := Transport.waterResult p
  let row := regionalRow
  ⟨src,[row answer.1 "Vessel.",
    row p.seaplane "Seaplane excluded.",
    row p.permanentlyFixedMechanicallyControlledCourse "Mechanically guided or restricted permanent course excluded.",
    row p.oarsOrPaddlesOnlyByDesign "Oars or paddles alone excluded.",
    row (p.sailType && p.lengthInches ≤ 96) "Sail type at most eight feet excluded.",
    row answer.2 "Include motor or component sold together even if detachable."]⟩
def sailingBoat : Transport.Watercraft := ⟨true,false,false,false,true,97,true⟩
def retailerAssetRows (src : String) (p : Transport.Transaction) : Plan RegionalEffect :=
  let retailer := RetailTransactionsLaw.transferRetailer p
  ⟨src,[regionalRow (retailer == some .seller) "Seller is retailer by reason of the retail sale.",
    regionalRow (retailer == some .dealerMustHoldPermitAndRemit) "Notifying licensed dealer is retailer. Hold permit and remit as for own account."]⟩
def lesseeRows (src : String) (p : Transport.LeaseEnd) : Plan RegionalEffect :=
  let row := regionalRow
  ⟨src,[row (Transport.resale p).1 "Presume resale." ++
      row (Transport.swift p && p.contraryEvidence) "Evidence of disposition other than resale before use rebuts presumption.",
    row p.acquiredFromLessor372AtEnd "Legislature recognizes document delays for transfers to third parties.",
    row p.usedAfterEnd "No exemption for lessee use after lease ends."]⟩
def leaseBuyout : Transport.LeaseEnd := ⟨true,true,10,false,false⟩
def dealerVehicle : Transport.Transaction :=
  {RetailTransactionsLaw.privateVehicle with throughLicensedDealerWhoGaveNotice := true}
def vehicleSaleRows (src : String) (p : Transport.Transaction) : Plan RegionalEffect :=
  let row := regionalRow
  if src == "6282" then
    ⟨src,[row (Transport.exempt82 p) "Exclude gross receipts from sales tax.",
      row (Transport.registered p.asset && p.lease) "Lease rentals remain outside this exemption."]⟩
  else
    ⟨src,[row (Transport.exempt83 p) "Exclude gross receipts from sales tax.",
      row (Transport.bar83 p) "Exception bars exemption.",
      row (Transport.identified p.asset && (p.licensedManufacturerRemanufacturerDealerDismantler || Transport.byDealer p))
        "Identified vehicle sold by specified licensed retailer.",
      row (Transport.craft p.asset && p.brokerCollectsSalesTaxReimbursementBetweenPrivateParties)
        "Vessel or aircraft broker collected reimbursement on private-party sale."]⟩
def relatedAssetRows (src : String) (x : Transport.Related) : Plan RegionalEffect :=
  let covers := Transport.listed x.sale.asset
  let t := x.trust.getD ⟨false,false,false,false,false⟩
  let row := regionalRow
  ⟨src,[row (Transport.exempt85 x) "Exempt sale and use.",
    row (covers && Transport.family x) "Nonbusiness family sale meets relationship and age requirements.",
    row (covers && x.trust.any Transport.toTrust) "Revocable trust meets every condition.",
    row t.unrestrictedSellerRevocation "Unrestricted seller revocation.",
    row t.beneficialOwnershipUnchanged "Beneficial ownership unchanged.",
    row t.wholeReversion "Whole reversion to seller.",
    row (t.solePriceAssumesExistingLoan && t.transferredItemSoleCollateral)
      "Only consideration is loan assumption with this property alone as collateral."]⟩

def vehicleDelinquency (yes : Bool) (x : Registration.Application) : List (Norm RegionalEffect) :=
  let failure := x.submittedStamp.isNone || x.unpaidWhenRequired > 0 || x.lateAgencyReturn
  regionalRow (yes && failure) "Chapter 5 interest and penalties apply to the unpaid amount." ++
    regionalAmount (yes && failure) (Registration.defaults x).chapter5OnUnpaidAmount
def directUsePaymentRows (src : String) (c : Registration.Chapter) (q : RetailTransactionsLaw.Filing) : Plan RegionalEffect :=
  let valid := q.form.submittedStamp.all (fun d => (scheduleDate d).valid)
  let yes := Registration.trigger q.trans c && valid
  let result := Registration.payable (q.trans,q.form)
  let row := regionalRow
  ⟨src,[seek (!valid) "Check application date." ++
      row yes (if result.purchaserPays == .housing then "Buyer pays use tax due to HCD. Retailer cannot collect."
        else "Buyer pays use tax due to DMV. Retailer cannot collect."),
    row (yes && result.consequences.penalty6591NoInterestForApplication) "Section 6591 penalty without interest for late application.",
    row (yes && result.relievedOf6452) "Application discharges buyer's §6452 filing obligation.",
    vehicleDelinquency yes q.form]⟩

def dealerSubmissionValid (s : Registration.Submission) :=
  let good := fun stamp => (scheduleDate stamp).valid
  good s.dealer.saleStamp && good s.dealer.firstLicenseStamp && s.dealer.approvedOperationalStart.all good &&
    good s.reportingBegan && s.reportingBegan ≤ s.dealer.saleStamp &&
    s.filing.submittedStamp.all (fun d => good d && s.dealer.saleStamp ≤ d) &&
    (!s.exemption.grantAfterConsultation || (good s.exemption.eligibilityStamp &&
      s.exemption.daysSinceNoticeOfGround.all (fun days =>
        civilDay (scheduleDate s.exemption.eligibilityStamp)+days ≤ civilDay (scheduleDate s.dealer.saleStamp))))
def dealerSubmissionRows (src : String) (s : Registration.Submission) : Plan RegionalEffect :=
  let d := s.dealer
  let e := s.exemption
  let subject := Registration.covered s
  let valid := subject && dealerSubmissionValid s && !Registration.irregular s
  let yes := valid && !Registration.exempted s
  let duty := Registration.obligation s
  let filed := yes && duty.deemedReturnDateForReportedAmounts.isSome
  let grant := valid && e.grantAfterConsultation
  let eligible := subject && (scheduleDate e.eligibilityStamp).valid && Registration.mayGrant e
  let row := regionalRow
  ⟨src,[
    row yes "Licensed dealer pays applicable sales and district use tax to DMV." ++
      regionalAmount yes duty.toDMV ++ seek (subject && !valid) "Verify schedule, dates, exemption grant and revocation.",
    row true "2021 amendment to subdivision (a) declares existing law.",
    row (yes && duty.consequences.penalty6591NoInterestForApplication) "Section 6591 penalty without interest on late application.",
    row filed "DMV application serves as CDTFA return as to amounts reported.",
    [clause filed False (.begins (scheduleDate (duty.deemedReturnDateForReportedAmounts.getD 0)))],
    row filed "Return subject to this part.",
    row (yes && s.reportingBegan ≥ 20210101) "Subdivision (c) amendments cover this reporting period.",
    vehicleDelinquency yes s.filing,
    row true "Act adding subdivision (d) declares existing law.",
    row (d.seller == .licensed11700) "Dealer within statutory class.",
    row (d.seller != .licensed11700 && d.seller != .other)
      "Franchise, RV franchise, manufacturer, remanufacturer, dismantler or specified lessor-retailer excluded.",
    row (subject && d.firstLicenseStamp ≥ 20190101) "Newly licensed dealer.",
    row true "DMV shall establish necessary additional requirements by regulation.",
    [clause subject False (.begins ⟨2021,1,1⟩)],
    row subject "DMV may establish an operational compliance schedule." ++
      [clause valid False (.begins (scheduleDate (Registration.start d)))],
    row (subject && Registration.early d) "Newly licensed, reinstated or underreporting dealer starts January 1, 2021.",
    row (subject && !Registration.early d) "Other dealers comply by January 1, 2023, subject to authorized delay.",
    row (subject && !Registration.early d && d.previousSales > 300)
      "For operational needs CDTFA in consultation with DMV may defer to January 1, 2026 at latest.",
    row eligible "CDTFA in consultation with DMV may grant exemption at eligibility test, including to dealers already paying DMV." ++
      row (grant && !e.revoked) "Granted exemption from DMV payment applies.",
    row (grant && Registration.mayRevoke e) "CDTFA may revoke after 30 days from notice of ground." ++
      row (grant && e.revoked) "Exemption revoked.",
    row (grant && e.failedStandingSince) "Loss of good standing.",
    row (grant && e.below1000InYearBeginningOnOrAfterEffectiveDate) "Fewer than 1,000 retail sales in qualifying calendar year.",
    row (e.priorQuartersTimelyIncludingPrepayments.length == 12 && e.priorQuartersTimelyIncludingPrepayments.all id)
      "Good standing at issuance based on twelve immediately preceding quarters of timely returns and remittance including prepayments."]⟩

theorem boat_and_lease_limits :
    Transport.waterResult sailingBoat = (true,true) ∧
    Transport.waterResult {sailingBoat with lengthInches := 96} = (false,false) ∧
    Transport.resale leaseBuyout = (true,false) ∧
    Transport.resale {leaseBuyout with daysToThirdParty := 11} = (false,false) := by decide +kernel
theorem bidder_and_retailer_limits :
    SalesAct.accepts (auctionProof salvageProof) ∧
    !SalesAct.accepts (auctionProof {salvageProof with adequateExplanationOnForm := false}) ∧
    !Transport.exempt82 dealerVehicle ∧ !Registration.trigger dealerVehicle .registered ∧
    !Transport.exempt83 (RetailTransactionsLaw.privateBoat true) ∧
    !Transport.exempt85 (RetailTransactionsLaw.trustTransfer true) := by decide +kernel
theorem authorized_delay_requires_more_than_three_hundred :
    let d := {(Registration.dealerCase false).dealer with firstLicenseStamp := 20180701}
    dealerSubmissionValid (Registration.dealerCase false) ∧
    Registration.latest {d with previousSales := 300} = 20230101 ∧
    Registration.latest {d with previousSales := 301} = 20260101 ∧
    Registration.start {d with previousSales := 301} = 20210101 := by decide +kernel
end TaxLaw.StateProcedureLaw
