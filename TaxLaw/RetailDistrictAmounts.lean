import TaxLaw.DistrictTaxCredits
namespace TaxLaw.StateProcedureLaw
open Lean CodeConstructionLaw

def districtBaseRow (r : RetailPrice) (ready : Bool) : List (Norm DistrictTaxEffect) :=
  [clause ready False (.cents (localBillCents r)),
   clause ready False (.instruction "Base excludes state, Bradley-Burns and state-administered district sales, transactions and use taxes.")]
def fixedContractRow (q : DistrictPurchase) (d : TaxDistrict) (active seller : Bool) :
    List (Norm DistrictTaxEffect) :=
  [clause (active && protectsFixedAmount q d seller) False
     (.instruction (if seller then "Exempt the sale or covered continuing-sale lease period."
       else "Exempt the use or covered continuing-purchase lease period.")),
   clause (active && canTerminateContract q) False
     (.instruction "Any party's unconditional right to terminate upon notice defeats the obligation for this period, whether exercised or not.")]
def districtSaleRows (key : String) (x : DistrictInvoice) : Plan DistrictTaxEffect :=
  let q := x.purchase
  let d := x.district
  let ready := coherentDistrictInvoice x
  let inForce := districtOpenOn d q.order.sale.date
  let active := ready && inForce
  let o := districtOrder q d true
  let origin := active && canTaxDistrictSale q && o.sellerInsideOriginSitus
  ⟨key,[
    districtClause inForce "Ordinance must levy a transactions tax on the privilege of retail sales in the district.",
    [clause (inForce && standardDistrictRate d.ppm) False (.ratePPM d.ppm),
     clause active False (districtMoney (saleMillionths q d)),
     clause origin (Local.transExempt o (districtDefinition q d))
       (.instruction "Impose the district rate on this retailer's taxable retail receipts."),
     clause (¬ready) False (.review "Verify date, individual ordinance, place of sale, rate, price and contract.")],
    [clause inForce False (.instruction "Incorporate consistent Part 1 sales tax provisions with district substituted as taxing agency."),
     clause (inForce && q.sellerPermit6067) False (.instruction "No additional transactor's permit is required.")],
    districtClause inForce "Automatically incorporate consistent subsequent sales tax amendments. Preserve the district board's rate.",
    districtBaseRow q.order.price active,
    districtClause (origin && o.authorizedExclusiveNonfuelCarrierPrincipallyOutsideOrigin)
      "Exempt the nonfuel aircraft-carrier supplies principally used outside the county.",
    districtClause (origin && dispatchedOutsideDistrict q d)
      "Exempt the sale for use outside the district with qualifying delivery.",
    districtClause (active && transportDelivery q d false)
      "Out-of-district registration and the signed residence declaration satisfy delivery. Retain the evidence.",
    districtClause (active && transportDelivery q d true)
      "Commercial registration at an outside business and the signed operation declaration satisfy delivery.",
    fixedContractRow q d origin true]⟩

def additionalCaliforniaSale (q : DistrictPurchase) :=
  let r := q.order
  let localSale := match stateSaleLocation r.sale with
    | some (.inCalifornia _) => true
    | _ => false
  if r.sale.sellerIsRetailer && (stateSaleLocation r.sale).isSome &&
      (localSale || (r.dispatch != .customerPickup && r.deliveredHere.isSome))
  then localBillCents r.price else 0
def newlyEngagedAfterSale (q : DistrictPurchase) :=
  q.order.sale.sellerIsRetailer && economicDutyOperative q.order.sale.date && !districtEconomicDuty q &&
    Retail.reaches q.inOrDeliveredCalifornia (additionalCaliforniaSale q)
def districtUseRows (key : String) (x : DistrictInvoice) : Plan DistrictTaxEffect :=
  let q := x.purchase
  let d := x.district
  let ready := usableDistrictCredits x
  let inForce := districtOpenOn d q.order.sale.date
  let active := ready && inForce
  let nexus := independentDistrictNexus q d || districtEconomicDuty q
  let registered := q.order.sale.sellerIsRetailer && vehicleRegisteredHere q d
  let ordinary := nexus && districtParticipation q d
  let net := netAtDistrict x
  let used := active && usedInDistrict q d
  ⟨key,[
    [clause (inForce && standardDistrictRate d.ppm) False (.ratePPM d.ppm),
     clause active False (districtMoney net.liabilityCents),
     clause used (exemptDistrictUse q d || districtSaleApplies q d ||
       (activeOriginRates x ≥ activeUseRates x && !q.validResaleCertificate))
        (.instruction "Impose complementary use tax at the district rate on the sales price."),
     clause (¬ready) False (.review "Verify the complete district list, dates, situs, price, tax paid and earliest-enacted credit order.")],
    districtClause inForce "Use consistent Part 1 rules and substitute district for state in the taxing agency and §6203 nexus definition.",
    districtClause inForce "Include additional retailer nexus and collection provisions.",
    [clause (active && districtEconomicDuty q) False
       (.instruction "Combined California and California-delivery sales exceed $500,000. Retailer engaged in every district."),
     clause (active && newlyEngagedAfterSale q) False
       (.instruction "Economic collection duty starts immediately after this threshold sale.")],
    [clause (active && ordinary) registered
       (.instruction "Nexus and shipment, delivery or participation satisfy the ordinary collection rule."),
     clause (active && nexus && !ordinary) registered
       (.instruction "Without delivery or participation the ordinary collection rule imposes no duty."),
     clause active False (districtMoney net.retailerMustCollectCents),
     clause active False (districtMoney net.purchaserSelfReportsCents)],
    districtClause (active && registered)
      "Registration or licensing here establishes nexus and collection of applicable use tax independently of delivery or participation.",
    districtClause inForce "Automatically incorporate consistent Part 1 use-tax amendments without changing the board's rate.",
    districtBaseRow q.order.price active,
    [clause active False (districtMoney net.creditCents),
     clause (used && eligibleDistrictCredit x > 0) False
       (.instruction "Apply documented transaction tax or reimbursement once, in order of the earliest enacted eligible ordinance.")],
    [clause (used && q.exemption6366Or6366_1) False (.instruction "Preserve the §§6366 and 6366.1 exemptions."),
     clause (used && (districtDefinition q d).qualifyingNonfuelAircraftUse) False
       (.instruction "Exempt this direct and exclusive certificated common-carrier use for compensation.")],
    fixedContractRow q d used false,
    districtClause (economicDutyOperative q.order.sale.date) "The added statewide economic nexus rule operates from April 25, 2019."]⟩

def pickupPurchase : DistrictPurchase :=
  ⟨localPickup,none,none,none,some 2,false,false,false,false,false,true,none,
    ⟨⟨50000000,0,0⟩,⟨49000000,1000000,0⟩⟩⟩
def sampleDistrict (n ppm : Nat) (sites : List Nat) (paid : Nat) : TaxDistrict :=
  ⟨n,sites,⟨2023,n,1⟩,⟨2025,1,1⟩,none,ppm,false,.none,false,false,false,
     false,false,paid⟩
def pickupOrigin := sampleDistrict 1 5000 [1] 500
def pickupCounty := sampleDistrict 2 5000 [1,2] 500
def earlierUse := sampleDistrict 3 2500 [2] 0
def laterUse : TaxDistrict := {sampleDistrict 4 5000 [2] 0 with
  orderSolicitedOrReceivedHereDirectlyOrThroughAuthorizedPerson := true}
def purchaseAtStore : DistrictInvoice :=
  ⟨pickupPurchase,[],pickupOrigin,[pickupCounty,earlierUse,laterUse]⟩
def laterDistrictBill : DistrictInvoice :=
  ⟨pickupPurchase,[pickupOrigin,pickupCounty,earlierUse],laterUse,[]⟩
def reachedDistrictNexus : DistrictPurchase :=
  {pickupPurchase with inOrDeliveredCalifornia := ⟨⟨50000000,0,0⟩,⟨49000000,1000001,0⟩⟩}
set_option maxRecDepth 8192 in
theorem overlap_and_threshold_sale :
    usableDistrictCredits laterDistrictBill ∧
    ¬districtEconomicDuty pickupPurchase ∧ newlyEngagedAfterSale pickupPurchase ∧
    districtEconomicDuty reachedDistrictNexus ∧
    districtMoney (saleMillionths pickupPurchase pickupOrigin) = .cents 500 ∧
    districtMoney (useBeforeCredit laterDistrictBill pickupCounty) = .cents 0 ∧
    districtMoney (netAtDistrict laterDistrictBill).creditCents = .cents 250 ∧
    districtMoney (netAtDistrict laterDistrictBill).purchaserSelfReportsCents = .cents 250 ∧
    districtMoney (netAtDistrict {laterDistrictBill with purchase := reachedDistrictNexus}).retailerMustCollectCents =
       .cents 250 := by decide +kernel
def personalCarInvoice : DistrictPurchase :=
  {pickupPurchase with registered := some ⟨.noncommercial4000,some (.california 2),false,true,true,false⟩}
def sellerBoundInvoice : DistrictPurchase :=
  {pickupPurchase with fixed := some ⟨⟨2024,12,31⟩,⟨2024,12,31⟩,true,true,true,true,false,false⟩}
theorem vehicles_and_separate_lease_parties :
    dispatchedOutsideDistrict personalCarInvoice pickupOrigin ∧
    districtMustCollect personalCarInvoice earlierUse ∧
    ¬declaredOutside false ⟨.commercial4000,some (.california 2),true,true,true,false⟩ [1] ∧
    protectsFixedAmount sellerBoundInvoice pickupOrigin true ∧
    ¬protectsFixedAmount sellerBoundInvoice pickupOrigin false ∧
    districtMoney 1250 = .millionthsOfCent 1250 := by decide +kernel
end TaxLaw.StateProcedureLaw
