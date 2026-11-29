import TaxLaw.CourtCompensation
namespace TaxLaw.TraderRights
open SourceReading Merchants Lean California.Sales
inductive Improvement where
  | infrastructureAndPreservation | safetyMaintenance | technology | security | disabilityAccess
  | energyEfficiency | publicPolicyUpgrade | other
  deriving ToJson, FromJson, Repr, DecidableEq
structure Event where
  county : String
  withinIdentifyingJurisdictionProperRequest : Bool
  alreadyReceivingForVenue : Bool
  oldestStructureYear : Nat
  nationalHistoricLandmark : Bool
  continuousLiveTicketedYearsOver50 : Bool
  fixedSeats : Nat
  hostsLiveEntertainmentOrSport : Bool
  publiclyOwned : Bool
  confirmed : Bool
  liveWithPublicTickets : Bool
  onGroundsOnEventDay : Bool
  occurred : Date
  city : String
  ordinaryTaxableMerchandiseCents : Nat
  useOfGrant : Improvement
  deriving ToJson, FromJson, Repr
def historic (e : Event) :=
  (e.oldestStructureYear < 1940 || e.nationalHistoricLandmark || e.continuousLiveTicketedYearsOver50) &&
  e.fixedSeats ≥ 15000 && e.hostsLiveEntertainmentOrSport && e.publiclyOwned
def listedArea (q : Event) := ["Alameda","Santa Clara","Los Angeles"].contains q.county
def canConfirm (q : Event) := listedArea q && historic q && q.withinIdentifyingJurisdictionProperRequest &&
  !q.alreadyReceivingForVenue
def separateSale (q : Event) :=
  listedArea q && historic q && q.confirmed && q.liveWithPublicTickets &&
  q.onGroundsOnEventDay && q.occurred.stamp ≤ 20290630
structure Report where
  qualifiesForNewConfirmation : Bool
  segregateVenueSales : Bool
  qualifiedSalesCents : Nat
  preliminaryBudgetContributionCents : Nat
  authorizedImprovement : Bool
  merchandiseTaxCents : Nat
  deriving Repr, ToJson, DecidableEq
def venue (q : Event) (rate : Nat) : Report :=
  let yes := separateSale q
  let amt := if yes then q.ordinaryTaxableMerchandiseCents else 0
  ⟨canConfirm q,yes,amt,nearest amt 5,q.useOfGrant != .other,gross q.ordinaryTaxableMerchandiseCents 0 rate⟩
def restoration : Article "CA:7103" :=
  ⟨direct (fun x : Event × Nat => x.1.occurred.stamp < 20301101)
   (fun x => (venue x.1 x.2,"Review aggregate. Report by Nov. 1. Budget 5%. Pro rata report in 15 days and transfer appropriated sums in 30."))⟩
def ticketDay (x : Event) : Except String Report := do
  if !x.occurred.valid2025 || x.oldestStructureYear < 1 || x.oldestStructureYear > x.occurred.year ||
     (x.confirmed && (!listedArea x || !historic x)) then
    throw "Confirm actual venue, determination and taxable merchandise amounts."
  let some rate := locationRate x.occurred (.verifiedCity x.county x.city) | throw "Check city and county."
  return venue x rate
def stadium (publicSale : Bool) : Event :=
  ⟨"Los Angeles",true,true,1938,false,false,15000,true,true,true,publicSale,true,
     ⟨2025,11,15⟩,"Los Angeles",1000000,.disabilityAccess⟩
theorem allocation_not_additional (q : Event) (r : Nat) :
    (venue {q with confirmed := false} r).merchandiseTaxCents = (venue q r).merchandiseTaxCents ∧
    (venue {q with confirmed := false} r).preliminaryBudgetContributionCents = 0 := by
  simp [venue,separateSale,nearest]
end TaxLaw.TraderRights
