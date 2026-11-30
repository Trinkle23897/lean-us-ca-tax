import TaxLaw.MarginalProductionYear
import TaxLaw.Options

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw
open California (Date)

structure DieselFacility where
  firstCreditYearStart : Date
  mustComply : Date
  complianceCosts : List (Date × Nat)
  peakRefineryWorkers : Nat
  dailyRuns2002 : Nat
  retained2002 : Nat
  sulfurPpmAndGallons : List (Nat × Nat)
  completeApplicationReceived : Date
  checkedThrough : Date
  certificationNotice : Option (Date × Bool)
  previouslyDetermined : Nat
  electOut : Bool
  cooperative : Bool
  timelyApportionmentByPatronage : Bool
  assigned : Nat
  paymentPeriodEnd : Date
  patronNotice : Option Date
  decreaseOfPriorApportionment : Nat
  relatedRefineriesAndAmountsConfirmed : Bool
  deriving Repr, ToJson, FromJson

def endOfCosts (x : DieselFacility) : Date :=
  let endDate := ISO.afterMonths x.mustComply 12
  if endDate.stamp < 20091231 then endDate else ⟨2009,12,31⟩
def qualifyingDieselCosts (x : DieselFacility) :=
  (x.complianceCosts.map (fun p =>
    if p.1.valid && 20030101 ≤ p.1.stamp && p.1.stamp ≤ (endOfCosts x).stamp then p.2 else 0)).sum
def dieselDeadline (x : DieselFacility) := ISO.afterMonths x.firstCreditYearStart 30
def refinerFuel (x : DieselFacility) : Production.Sulfur :=
  let gallons := (x.sulfurPpmAndGallons.map (fun p => if p.1 ≤ 15 then p.2 else 0)).sum
  let reviewed := min (civilDay x.checkedThrough) (civilDay (dieselDeadline x))
  let elapsed := reviewed - civilDay x.completeApplicationReceived
  let result := x.certificationNotice.map (fun p =>
    p.2 && (p.1.stamp ≤ (dieselDeadline x).stamp || elapsed > 60))
  ⟨x.peakRefineryWorkers ≤ 1500 && min x.dailyRuns2002 x.retained2002 ≤ 205000,
    result,elapsed,gallons,qualifyingDieselCosts x,x.dailyRuns2002,x.previouslyDetermined⟩
def refineryKnown (x : DieselFacility) :=
  x.relatedRefineriesAndAmountsConfirmed && x.firstCreditYearStart.valid &&
    x.firstCreditYearStart.year ≤ 2025 && (dieselDeadline x).valid && x.mustComply.valid &&
    (endOfCosts x).valid && x.complianceCosts.all (fun p => p.1.valid) &&
    x.completeApplicationReceived.valid && x.checkedThrough.valid &&
    x.checkedThrough.stamp ≥ x.completeApplicationReceived.stamp &&
    !(x.certificationNotice.any (fun p => !p.1.valid ||
      p.1.stamp < x.completeApplicationReceived.stamp || p.1.stamp > x.checkedThrough.stamp))
def refineryGrant (x : DieselFacility) :=
  let p := refinerFuel x
  if refineryKnown x && !x.electOut && p.smallRefinerEligible && Production.presumed p then
    Production.diesel p else 0

theorem notice_of_denial_ends_credit (x : DieselFacility) (d : Date) :
    refineryGrant {x with certificationNotice := some (d,false)} = 0 := by
  simp [refineryGrant,refinerFuel,Production.presumed]

def patronCutoff (x : DieselFacility) :=
  let n := x.patronNotice.getD x.paymentPeriodEnd
  if n.stamp < x.paymentPeriodEnd.stamp then n else x.paymentPeriodEnd

def dieselRows (x : DieselFacility) : CreditRows :=
  let k := refineryKnown x
  let p := refinerFuel x
  let costLimit := DRD.ratio (50000-(p.runs2002-155000)) 200000 p.costs
  let n := refineryGrant x
  let coop := k && x.cooperative && x.timelyApportionmentByPatronage
  let assigned := if coop then x.assigned else 0
  let valid := k && assigned ≤ n &&
    (!coop || (x.paymentPeriodEnd.valid && (x.patronNotice.getD x.paymentPeriodEnd).valid))
  let reduced := x.cooperative && x.decreaseOfPriorApportionment > 0
  let pending := x.certificationNotice.isNone && !Production.presumed p &&
    x.checkedThrough.stamp ≤ (dieselDeadline x).stamp
  [[money (valid && !pending) n, fractional (valid && p.smallRefinerEligible) p.gallons 20,
    clause (!valid || pending) False (.review "Confirm group, cost period, Treasury certification status and patron allocations.")],
   [money k (costLimit-x.previouslyDetermined)],
   [money k costLimit],
   [money k x.previouslyDetermined],
   [fractional (k && p.runs2002 > 155000) ((50000-(p.runs2002-155000))*p.costs) 200000],
   [note k "Test refiner and facility separately."],
   [note (k && p.smallRefinerEligible) "Small business refiner."],
   [clause k (x.peakRefineryWorkers > 1500) (.count x.peakRefineryWorkers)],
   [note (min x.dailyRuns2002 x.retained2002 ≤ 205000) "2002 runs or retained production at most 205,000 barrels."],
   [money k p.costs],
   [note k "Count only Highway Diesel Fuel Sulfur Control compliance costs."],
   [clause k False (.date (endOfCosts x)), note k "Period begins January 1, 2003."],
   [clause k False (.count p.gallons), note k "At most 15 ppm sulfur."],
   [note k "For the 2002 measure include facilities owned by the refiner or related persons on April 1, 2003."],
   [clause k False (.date (dieselDeadline x)), note (k && Production.presumed p) "Certification obtained or presumed on time."],
   [clause k False (.date x.completeApplicationReceived), note k "Application includes capacity and operating data."],
   [note (k && x.certificationNotice.isNone && Production.presumed p) "Presume certification after 60 days until notified."],
   [note k "Apply special deficiency-assessment period."],
   [clause k False (.count (civilDay x.completeApplicationReceived+60)),
    note k "Statutory three-year period ends on the review-period endpoint above, in civil days."],
   [note k "Override otherwise applicable bars to assessment before expiration."],
   [money (coop && valid) assigned],
   [note coop "Timely and irrevocable for the year."],
   [money (x.cooperative && valid) (n-assigned)],
   [clause (coop && valid) False (.date (patronCutoff x)),
    note (coop && valid) "Patron uses first taxable year ending on or after this date."],
   [money reduced x.decreaseOfPriorApportionment],
   [money reduced 0, note reduced "No tax increase to patron."],
   [money reduced x.decreaseOfPriorApportionment, note reduced "Increase cooperative tax."],
   [note reduced "Exclude increase from credit and §55 computations."],
   [money x.electOut 0]]

def dieselNotice (marchDay : Nat) : DieselFacility :=
  ⟨⟨2025,1,1⟩,⟨2009,4,1⟩,[(⟨2009,12,31⟩,100000),(⟨2010,1,1⟩,100000)],
   1500,155000,155000,[(15,200000),(16,8000)],⟨2025,1,1⟩,⟨2025,3,marchDay⟩,
   none,0,false,true,true,2000,⟨2026,9,15⟩,some ⟨2026,4,1⟩,40,true⟩

theorem both_diesel_limits :
    refineryGrant (dieselNotice 2) = 0 ∧ refineryGrant (dieselNotice 3) = 10000 ∧
    refineryGrant {(dieselNotice 3) with dailyRuns2002 := 195000} = 5000 ∧
    refineryGrant {(dieselNotice 3) with dailyRuns2002 := 205000} = 0 := by decide +kernel

end TaxLaw.BusinessCreditsLaw
