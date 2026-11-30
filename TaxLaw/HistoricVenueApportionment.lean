import TaxLaw.TreasuryRetailReceipts

namespace TaxLaw.StateProcedureLaw
open Lean CodeConstructionLaw
open California (Date)
open TraderRights (Event)

structure VenueYear where
  exhibit : Event
  identifyingCityInListedCounty : Bool
  identifiedByListedCounty : Bool
  qualifyingRetailerKnownOrReasonablyKnown : Bool
  notified : Option Date
  fiscalYear : Nat
  otherSegregatedSalesForVenue : Nat
  estimatedNetCorrection : Int
  otherVenueAdjustedSalesStatewide : Nat
  nextBudgetEnacted : Date
  statewideAppropriation : Nat
  controllerPaidCityOrCounty : Nat
  plannedAllocationToVenue : Nat
  deriving Repr, ToJson, FromJson
def venueJurisdiction (x : VenueYear) :=
  TraderRights.listedArea x.exhibit && (x.identifiedByListedCounty != x.identifyingCityInListedCounty)
def venueExists (x : VenueYear) :=
  let e := x.exhibit
  e.oldestStructureYear > 0 && e.oldestStructureYear ≤ e.occurred.year && TraderRights.historic e
def segregateEvent (x : VenueYear) :=
  let e := x.exhibit
  venueJurisdiction x && venueExists x && e.occurred.valid && e.occurred.year ≥ 2024 && TraderRights.separateSale e
def venueSeparation (x : VenueYear) :=
  if segregateEvent x && projectFiscal x.exhibit.occurred == x.fiscalYear then x.exhibit.ordinaryTaxableMerchandiseCents else 0
def segregatedVenueSales (x : VenueYear) := venueSeparation x+x.otherSegregatedSalesForVenue
def adjustedVenueSales (x : VenueYear) := (segregatedVenueSales x : Int)+x.estimatedNetCorrection
def venueProRata (x : VenueYear) : Option Rat := do
  let s := adjustedVenueSales x
  let total := s.toNat+x.otherVenueAdjustedSalesStatewide
  guard (venueJurisdiction x && venueExists x && x.exhibit.confirmed && s ≥ 0 && total > 0 &&
    2023 ≤ x.fiscalYear && x.fiscalYear ≤ 2028 && x.nextBudgetEnacted.valid &&
    x.nextBudgetEnacted.stamp > (Date.mk (x.fiscalYear+1) 6 30).stamp && x.nextBudgetEnacted.stamp < 20301101)
  return (x.statewideAppropriation : Rat)*s.toNat/total
def warnedVenueSeller (x : VenueYear) :=
  x.notified.any (fun d => d.valid && (California.Statute.plusDays 10 d).stamp ≤ x.exhibit.occurred.stamp)
def venueCommissionRows (src : String) (p : VenueYear) : Plan RegionalEffect :=
  let e := p.exhibit
  let old := 0 < e.oldestStructureYear && e.oldestStructureYear < 1940
  let active := withinProgram ⟨2024,1,1⟩ ⟨2030,10,31⟩ e.occurred
  let eligible := venueJurisdiction p && venueExists p
  let confirmed := eligible && e.confirmed
  let event := active && confirmed && e.liveWithPublicTickets
  let notify := event && e.occurred.stamp ≤ 20290630 && p.qualifyingRetailerKnownOrReasonablyKnown
  let reporting := confirmed && p.fiscalYear ≥ 2023 && p.fiscalYear ≤ 2029
  let corrected := adjustedVenueSales p
  let a := venueProRata p
  let allocation := a.isSome
  let statutory := e.useOfGrant != .other && p.plannedAllocationToVenue == p.controllerPaidCityOrCounty
  let spending := fun purpose => regionalRow (allocation && e.useOfGrant == purpose) "Authorized use for this venue."
  let november := dueOn reporting ⟨p.fiscalYear+1,11,1⟩
  let test := fun b => regionalRow b "Condition met."
  ⟨src,[
    regionalRow active "Use statutory venue and event definitions.",
    test (venueJurisdiction p && p.identifyingCityInListedCounty), test confirmed, test (TraderRights.listedArea e),
    regionalRow active "Historic Venue Restoration and Resiliency Fund.",
    test (venueExists p),test (old || e.nationalHistoricLandmark || e.continuousLiveTicketedYearsOver50),
    test old,test e.nationalHistoricLandmark,test e.continuousLiveTicketedYearsOver50,
    test (e.fixedSeats ≥ 15000),test e.hostsLiveEntertainmentOrSport,test e.publiclyOwned,test event,
    regionalRow (segregateEvent p) "Report event sales separately by venue on prescribed line or form." ++
      regionalAmount (segregateEvent p) e.ordinaryTaxableMerchandiseCents,
    regionalRow active "Create fund in State Treasury.",
    regionalRow active "Continuous appropriation regardless of fiscal year.",
    regionalRow reporting "Report prior fiscal year by venue to Finance." ++ november ++ regionalAmount reporting (segregatedVenueSales p),
    regionalRow reporting "Review for errors. Sampling is permitted.",
    regionalRow reporting "Report errors and estimated effect." ++ measured reporting p.estimatedNetCorrection,
    regionalRow (reporting && corrected ≥ 0) "Include statewide amount in next Governor's Budget." ++
      measured (reporting && corrected ≥ 0) ((corrected.toNat+p.otherVenueAdjustedSalesStatewide : Nat)/ (20 : Rat)),
    regionalRow allocation "Finance reports allocations to Controller." ++ dueOn allocation (California.Statute.plusDays 15 p.nextBudgetEnacted),
    regionalRow allocation "Share for identifying jurisdiction attributable to this venue." ++ measured allocation (a.getD 0),
    regionalAmount allocation p.statewideAppropriation ++ dueOn allocation (California.Statute.plusDays 30 p.nextBudgetEnacted),
    regionalRow allocation "Annually allocate as promptly as feasible per Finance report." ++ startsOn allocation ⟨2025,1,1⟩,
    test (allocation && statutory),spending .infrastructureAndPreservation,spending .safetyMaintenance,spending .technology,
    spending .security, spending .disabilityAccess, spending .energyEfficiency,spending .publicPolicyUpgrade,
    regionalRow allocation "Distribute Controller amount to the identified venue." ++
      seek (allocation && !statutory) "Correct the venue use or distribution.",
    regionalRow (active && eligible) "Identify to CDTFA in prescribed manner.",
    regionalRow (active && eligible && TraderRights.canConfirm e) "Issue confirmation promptly.",
    regionalRow (active && e.alreadyReceivingForVenue) "No duplicate confirmation while a jurisdiction receives revenue.",
    regionalRow notify "Jurisdiction or designee must give known sellers ten days' advance notice." ++
      seek (notify && !warnedVenueSeller p) "Check timely seller notification.",
    regionalRow reporting "Deliver annual report to Assembly Revenue and Taxation and Senate Governance and Finance committees." ++ november,
    regionalRow reporting "Identify each venue and identifying jurisdiction.",
    regionalRow reporting "Include preceding fiscal year allocation by jurisdiction and venue.",
    regionalRow reporting "Controller supplies revenue data to CDTFA." ++ dueOn reporting ⟨p.fiscalYear+1,9,1⟩,
    regionalRow true "Repeal November 1, 2030."]⟩
def stadiumDistribution : VenueYear :=
  ⟨TraderRights.stadium true,true,false,true,some ⟨2025,11,5⟩,2025,10000,-10000,4000000,⟨2027,6,19⟩,200000,40000,40000⟩
theorem venue_distribution_uses_appropriation :
    warnedVenueSeller stadiumDistribution ∧
    warnedVenueSeller {stadiumDistribution with notified := some ⟨2025,11,6⟩} = false ∧
    venueProRata stadiumDistribution = some 40000 ∧
    segregateEvent {stadiumDistribution with exhibit := {(TraderRights.stadium true) with fixedSeats := 14999}} = false := by
  decide +kernel
end TaxLaw.StateProcedureLaw
