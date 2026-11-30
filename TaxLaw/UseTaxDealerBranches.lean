import TaxLaw.MarketRoleAndRelief
import TaxLaw.VersionsOfCollection

namespace TaxLaw.StateProcedureLaw
open Lean CodeConstructionLaw
open California (Date)
open SalesAct (Variant)

/-- Direct facts belong to the retailer under examination. Optional evidence
    substitutes §6044 volumes, with true selecting the platform. -/
structure DealerOrder where
  direct : SalesAct.Collection
  marketVolume : Option (PlatformTotals × Bool)
  congressionalProvisionsInOperation : Bool
  deriving Repr, ToJson, FromJson

def retailerOrder (p : DealerOrder) : SalesAct.Collection :=
  let x := p.direct
  let deliveries := (p.marketVolume.map fun (a,b) => participantVolume a b).getD x.retailer.stateDeliveries
  let networkException := x.date.year ≤ 2012 && x.independentGeneralNetworkOrdersOnly &&
    !p.congressionalProvisionsInOperation
  {x with
    retailer := {x.retailer with stateDeliveries := deliveries},
    otherSubstantialOrFederallyAllowed := x.otherSubstantialOrFederallyAllowed && !networkException}
def salesCollection (v : Variant) (p : DealerOrder) : Option PurchaseTax.Directive := do
  let x := retailerOrder p
  guard (20110923 ≤ x.date.stamp && x.finalJudicialTrigger.all (fun d => d.stamp ≥ 20190425) &&
    (!p.congressionalProvisionsInOperation || x.congressionalAuthorization))
  guard (p.marketVolume.all fun (a,b) =>
    let sale := onMarketDay a.day a.sale
    x.date == a.day && (if b then RetailTransactionsLaw.coveredPlatform sale.platform
                           else RetailTransactionsLaw.facilitatedRetail sale))
  GoodsLaw.underVersion v x

def dealerCollectionRows (src : String) (v : Variant) (p : DealerOrder) : Plan RegionalEffect :=
  let x := retailerOrder p
  let a := salesCollection v p
  let duty := a.getD ⟨.noDutyHere,false,false,false⟩
  let n := x.retailer
  let row := fun b => regionalRow (a.isSome && b)
  let common := [
    row duty.prescribedReceipt "Collect use tax from purchaser and give prescribed receipt." ++
      row (duty.reason == .sale) "At sale." ++ row (duty.reason == .taxableUse) "When first taxable." ++
      row (duty.reason == .noDutyHere) "No collection required under this provision." ++
      seek a.isNone "Verify version, dates, congressional or judicial trigger and identity of retailer.",
    row (duty.reason == .leasePayment) "Collect on lessee's payment.",
    row (SalesAct.engaged x v) "Retailer engaged for §§6202 and 6203.",
    row n.officeOrPlace "Local place of business, direct or indirect, temporary or permanent.",
    row (Retail.representative n.representative) "In-state agency or representative activity.",
    row x.rentalsOfPropertyHere "Rentals of property situated here."]
  let exemptShow := (n.representative matches .onlyTradeShows ..) && !Retail.representative n.representative
  let convention := row exemptShow "Trade-show presence excluded under representative test." ++
    row (n.representative matches .onlyTradeShows _ _ true)
      "Sale at show or on order there covered even below presence limits."
  let ending := [convention,row true "Tax limits only. Civil liability and CCP §410.10 jurisdiction unaffected."]
  let trigger := x.finalJudicialTrigger
  let courtDate := startsOn (trigger.any (fun d => d.valid && d.stamp ≥ 20190425)) (trigger.getD x.date)
  let rows := match v with
    | .original => [
        row (x.recurringSubstantialMailOrdersAndStateBenefits && x.congressionalAuthorization)
          "Recurring substantial mail solicitations with California facilities or services.",
        row x.congressionalAuthorization "Congressional act enacted. Mail test operative.",
        row duty.limitedToParts1And1_5 "Mail-only nexus limited to Parts 1 and 1.5.",
        row (x.independentGeneralNetworkOrdersOnly && !p.congressionalProvisionsInOperation)
          "Display and orders alone on unaffiliated general network excluded.",
        row p.congressionalProvisionsInOperation "Congressional provisions operative. Network exclusion ended."] ++ ending
    | .economic => [
        row (Retail.reaches n.stateDeliveries) "Exceeded $500,000 of California deliveries in current or preceding year." ++
          regionalAmount a.isSome n.stateDeliveries.prior.sum ++ regionalAmount a.isSome n.stateDeliveries.beforeThisSale.sum,
        row true "Aggregate §267(b) related parties."] ++ ending ++ [
        startsOn true ⟨2019,4,1⟩,regionalRow trigger.isSome "Repeal on final adverse substantial nexus decision." ++ courtDate]
    | .alternative =>
      let y := x.referralAgreement
      let refer := fun (test : SalesAct.Referral → Bool) => row (y.any test)
      [row x.qualifyingCombinedAndControlledServices "Controlled and combined group cooperating in in-state sales services.",
       refer SalesAct.referral "Qualifying paid in-state referral.",
       refer (·.previous12MonthsReferredCents > 1000000) "Referred sales over $10,000.",
       refer (·.previous12MonthsTotalCents > 100000000) "Cumulative sales over $1,000,000.",
       refer (fun q => q.ad && !q.basedOnSales) "Non-sales-based advertising excluded.",
       refer (fun q => q.localWebsite && !q.targetedSolicitation) "Local website ad without targeted solicitation excluded.",
       row true "Include §1504 affiliated retailers for referral test.",
       refer (·.establishedLackOfQualifyingReferrals) "Constitutionally sufficient referrals disproved."] ++
         ending ++ [regionalRow trigger.isSome "Contingent version begins on final adverse decision." ++ courtDate]
  ⟨src, common ++ rows⟩

structure LateEconomicDealer where
  registeredOn : Date
  economicRegistrationUnder6203c4 : Bool
  previouslyRegisteredOrRequired : Bool
  combinedInOrDeliveredLast12 : Retail.Volume
  failedCollectionAndRemittance : Bool
  goodFaith : Bool
  ordinaryCare : Bool
  willfulNeglect : Bool
  facilitator : Bool
  otherAgencyRequirements : Bool
  periodFrom : Date
  periodTo : Date
  deriving Repr, ToJson, FromJson
def economicFailure (p : LateEconomicDealer) : GoodsLaw.Defect :=
  ⟨p.economicRegistrationUnder6203c4 && !p.previouslyRegisteredOrRequired,p.failedCollectionAndRemittance,
   ⟨p.registeredOn,p.goodFaith && p.ordinaryCare && !p.willfulNeglect && p.otherAgencyRequirements,
    p.combinedInOrDeliveredLast12.sum,p.facilitator,p.periodFrom,p.periodTo⟩⟩
def dealerFailureRows (src : String) (p : LateEconomicDealer) : Plan RegionalEffect :=
  let b := GoodsLaw.discretion (economicFailure p)
  let row := regionalRow
  ⟨src,[row b "Discretionary department relief.",row b "§§6484, 6511 and 6591 penalties.",
    row b "All or part of interest.",row b "Retailer meets requirements.",
    row (p.registeredOn.valid && p.registeredOn.stamp ≥ 20190401 && p.economicRegistrationUnder6203c4)
      "Registered under economic nexus rule.",
    row (p.combinedInOrDeliveredLast12.sum ≤ 100000000) "Sales at most $1 million.",
    row (!p.previouslyRegisteredOrRequired) "New registration.",
    row (p.failedCollectionAndRemittance && p.goodFaith && p.ordinaryCare && !p.willfulNeglect) "Excusable collection error.",
    row p.facilitator "Facilitator ineligible.",row p.otherAgencyRequirements "Department's other conditions met.",
    row true "Aggregate §267(b) sales." ++ regionalAmount true p.combinedInOrDeliveredLast12.related,
    row (withinProgram ⟨2019,4,1⟩ ⟨2022,12,31⟩ p.periodFrom &&
      withinProgram p.periodFrom ⟨2022,12,31⟩ p.periodTo) "Period within relief window."]⟩

def marketplaceOrder (platform : Bool) : DealerOrder :=
  ⟨⟨buyerPlatformTotals.day,false,none,Cases.outSeller 0,false,false,false,none,false,false,false,false,true,false,false⟩,
   some (buyerPlatformTotals,platform),false⟩
def contingentReferral : DealerOrder :=
  let x := (marketplaceOrder false).direct
  ⟨{x with
    finalJudicialTrigger := some x.date,
    referralAgreement := some ⟨true,true,true,true,true,1000001,100000001,false⟩},none,false⟩
def historicShow : DealerOrder :=
  let x := (marketplaceOrder false).direct
  ⟨{x with
    date := ⟨2012,9,14⟩,historicalEditionOperativeBefore2012 := true,
    retailer := {x.retailer with representative := .onlyTradeShows 15 10000000 true}},none,false⟩
def newDealer : LateEconomicDealer :=
  ⟨⟨2019,4,1⟩,true,false,⟨95000000,5000000,0⟩,true,true,true,false,false,true,⟨2022,10,1⟩,⟨2022,12,31⟩⟩
theorem platform_volume_and_trigger :
    (salesCollection .economic (marketplaceOrder false)).map (·.reason) = some .noDutyHere ∧
    (salesCollection .economic (marketplaceOrder true)).map (·.reason) = some .sale ∧
    salesCollection .economic contingentReferral = none ∧
    (salesCollection .alternative contingentReferral).map (·.reason) = some .sale ∧
    (salesCollection .original historicShow).map (·.reason) = some .sale ∧
    GoodsLaw.discretion (economicFailure newDealer) = true ∧
    GoodsLaw.discretion (economicFailure {newDealer with facilitator := true}) = false := by decide +kernel

end TaxLaw.StateProcedureLaw
