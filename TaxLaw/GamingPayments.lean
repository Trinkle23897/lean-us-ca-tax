import TaxLaw.EmploymentContributions
import TaxLaw.RateAuthority

namespace TaxLaw.BusinessCreditsLaw
open Lean

inductive GameType where
  | stateLottery | sweepstakesPoolOrLottery | pariMutuelRaceOrJaiAlai
  | otherWager | exemptSlotKenoBingo
  deriving Repr, DecidableEq, ToJson, FromJson

/-- Proceeds include property at fair market value. Enter combined
    stakes and proceeds where the W-2G aggregation rules require it. -/
structure WagerProceeds where
  kind : GameType := .otherWager
  cashCents : Nat := 0
  propertyCents : Nat := 0
  stakeCents : Nat := 0
  foreignSubject1441or1442 : Bool := false
  statementsOfWinnersProvided : Bool := false
  deriving Repr, ToJson, FromJson

def netWager (q : WagerProceeds) := q.cashCents+q.propertyCents-q.stakeCents
def meetsWagerTest (q : WagerProceeds) :=
  netWager q > 500000 && q.kind != GameType.exemptSlotKenoBingo &&
    ([GameType.stateLottery,.sweepstakesPoolOrLottery].contains q.kind ||
      netWager q ≥ 300*q.stakeCents)
def gamingBps := 100*((PersonalLaw.reference true 3).getD 0)
def incomeOnWager (q : WagerProceeds) :=
  if meetsWagerTest q && !q.foreignSubject1441or1442 then payrollPercent (netWager q) gamingBps else 0

def wageringRows (input : Option WagerProceeds) : CreditRows :=
  let q := input.getD {}
  let g := q.kind
  let info := input.isSome
  let eligible := meetsWagerTest q
  let levy := eligible && !q.foreignSubject1441or1442
  [[rateWhen levy gamingBps,payInCents levy (incomeOnWager q)],
   [note (eligible && q.foreignSubject1441or1442) "Apply foreign payment withholding"],
   [payInCents eligible (netWager q)],
   [countWhen (eligible && g == .otherWager) 300],
   [note (eligible && g == .stateLottery) "Direct or authorized agent wager with state lottery"],
   [money (eligible && (g == .sweepstakesPoolOrLottery || g == .pariMutuelRaceOrJaiAlai)) 5000],
   [note (eligible && g == .sweepstakesPoolOrLottery) "Threshold without odds test"],
   [countWhen (eligible && g == .pariMutuelRaceOrJaiAlai) 300],
   [payInCents info (q.cashCents+q.propertyCents)],
   [payInCents info (netWager q)],
   [payInCents (info && q.propertyCents > 0) q.propertyCents],
   [note (g == .exemptSlotKenoBingo) "Outside regular winnings withholding. Check backup separately"],
   [requireReview (levy && !q.statementsOfWinnersProvided) "Obtain signed names, addresses and TINs of all winners under penalties of perjury"],
   [note eligible "Treat as wages for §§3403, 3404 and related subtitle F provisions except §7205"]]

def racetrackPayout (cash : Nat) : WagerProceeds :=
  ⟨.pariMutuelRaceOrJaiAlai,cash,0,2000,false,true⟩

theorem wager_requires_net_odds :
    incomeOnWager (racetrackPayout 601999) = 0 ∧
    incomeOnWager (racetrackPayout 602000) = 144000 ∧
    incomeOnWager {racetrackPayout 502000 with kind := .stateLottery} = 0 ∧
    incomeOnWager {racetrackPayout 502100 with kind := .stateLottery} = 120024 ∧
    incomeOnWager {racetrackPayout 602000 with foreignSubject1441or1442 := true} = 0 :=
  by decide +kernel

/-- IRS Publication 15-T (2025), Indian gaming profits, tables 1–8.
    Thresholds and carried amounts are both in cents. The published
    lower thresholds are open. -/
def gamingTable : PayPeriod → List (Nat × Nat × Nat)
  | .weekly => [(28800,0,10),(51800,2300,12),(122100,10736,22),(227600,33946,24)]
  | .biweekly => [(57700,0,10),(103600,4587,12),(244100,21455,22),(455200,67889,24)]
  | .semiMonthly => [(62500,0,10),(112200,4970,12),(264500,23246,22),(493100,73538,24)]
  | .monthly => [(125000,0,10),(224400,9938,12),(529000,46488,22),(986300,147091,24)]
  | .quarterly => [(375000,0,10),(673100,29810,12),(1586900,139466,22),(2958800,441284,24)]
  | .semiAnnual => [(750000,0,10),(1346300,59625,12),(3173800,278925,22),(5917500,882550,24)]
  | .annual => [(1500000,0,10),(2692500,119250,12),(6347500,557850,22),(11835000,1765100,24)]
  | .daily => [(5770,0,10),(10360,459,12),(24410,2145,22),(45520,6789,24)]

def tribalElection (period : PayPeriod) (amount : Nat) :=
  let (low,higher,pct) := (gamingTable period).foldl
    (fun prior b => if amount > b.1 then b else prior) (0,0,0)
  higher+nearestPay ((amount-low)*pct) 100

/-- §3402(r)(2)–(3) applies the basic deduction, zero personal
    exemption and single rates through the fourth bracket. The
    separately elected IRS tables use their published thresholds. -/
def tribalAnnualNumerator (n : Nat) :=
  let taxable := n-1575000
  10*taxable+2*(taxable-1192500)+10*(taxable-4847500)+2*(taxable-10335000)

structure TribalPayment where
  memberNetClassIIorIII : Bool := false
  tribeElectsPublishedTables : Bool := false
  period : PayPeriod := .annual
  cents : Nat := 0
  deriving Repr, ToJson, FromJson

def tribalWithheld (q : TribalPayment) :=
  if !q.memberNetClassIIorIII then 0 else
  if q.tribeElectsPublishedTables then tribalElection q.period q.cents
  else
    let n := annualPeriods q.period
    nearestPay (tribalAnnualNumerator (n*q.cents)) (100*n)

def tribalDistributionRows (input : Option TribalPayment) : CreditRows :=
  let q := input.getD {}
  let a := q.memberNetClassIIorIII
  let n := annualPeriods q.period
  let total := q.cents*n
  let formula := a && !q.tribeElectsPublishedTables
  [[payInCents a (tribalWithheld q)],
   [payInCents formula (min total 1575000)],
   [money formula 15750],[money formula 0],
   [payInCents formula (nearestPay (tribalAnnualNumerator total) 100),rateWhen formula 2400],
   [payInCents formula total],[payInCents formula (total-1575000)],
   [note a "Use gaming definitions in effect at enactment"],
   [countWhen a n],
   [payInCents (a && !formula) (tribalElection q.period q.cents)],
   [note a "Chapter 24 wage treatment. Report payment and withholding on 1099-MISC and withholding on 945"]]

def perCapitaTribal (elect : Bool) : TribalPayment := ⟨true,elect,.monthly,600000⟩

theorem gaming_table_and_deduction :
    tribalWithheld (perCapitaTribal true) = 62108 ∧
    tribalWithheld (perCapitaTribal false) = 60742 ∧
    tribalWithheld ⟨true,false,.annual,1575000⟩ = 0 ∧
    tribalWithheld ⟨true,true,.annual,1575000⟩ = 7500 :=
  by decide +kernel

end TaxLaw.BusinessCreditsLaw
