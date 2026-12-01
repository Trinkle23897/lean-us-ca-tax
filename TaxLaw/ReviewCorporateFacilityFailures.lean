import TaxLaw.ReviewEvidence
import TaxLaw.ReviewCorporateSolicitationDays
import TaxLaw.FuelComplianceAssessments
import TaxLaw.FuelTradeRegistration
import TaxLaw.Procedure
import TaxLaw.BusinessDays

namespace TaxLaw.ReviewCorporate
open CodeConstructionLaw ReviewEvidence
open Lean (FromJson ToJson)

open California (Date)
open BusinessCreditsLaw (FuelTrader fuelCharge validTrade displayCharges displayRepeat)

structure DisplayEvent where
  vessel : Nat
  carryingTaxableFuel : Bool
  prescribedProofDisplayed : Bool
  cause : ReasonableCause
  deriving Repr, ToJson, FromJson

def displayFailure (x : DisplayEvent) : Option Bool :=
  unexcused (x.carryingTaxableFuel && !x.prescribedProofDisplayed) x.cause

structure DisplayMonth where
  start : Date
  events : List DisplayEvent
  /-- Other §6718 assessments for this month enter the next month's count. -/
  relatedOrPredecessor : Nat
  deriving Repr, ToJson, FromJson

def displaySchedule (prior lastMonth : Nat) : List DisplayMonth → Option Nat
  | [] => some 0
  | m :: tail => do
    guard (m.start.valid && m.start.day == 1 && m.start.stamp > lastMonth)
    let liable := (m.events.filter (fun e => displayFailure e == some true)).map (·.vessel)
    guard (m.events.all (fun e => (displayFailure e).isSome || liable.contains e.vessel))
    let next := prior + liable.eraseDups.length + m.relatedOrPredecessor
    let rest ← displaySchedule next m.start.stamp tail
    return displayCharges prior [liable] + rest

structure DisplayLedger where
  operator : FuelTrader
  priorMonthsIncludingRelatedAndPredecessor : Nat
  months : List DisplayMonth
  deriving Repr, ToJson, FromJson

def displayDollars (q : DisplayLedger) : Option Nat :=
  if q.operator.vesselOperator && q.operator.prescribed then
    displaySchedule q.priorMonthsIncludingRelatedAndPredecessor 0 q.months
  else some 0

def penaltyDollars (n : Option Nat) (needed : String) : List (Norm Effect) :=
  match n with
  | some dollars => [clause True False (.cents (100*dollars))]
  | none => [clause True False (.missing needed)]

def displayTerms (q : DisplayLedger) : List (Norm Effect) :=
  clause (q.operator.vesselOperator && q.operator.prescribed) False
    (.duty "Display the prescribed proof on each vessel transporting taxable fuel.") ::
  penaltyDollars (displayDollars q) "Ordered, unique calendar months or proof resolving a vessel's pending cause claim."

def firstVessel : DisplayEvent := ⟨1,true,false,.notShown⟩
def vesselMonths : DisplayLedger :=
  let b := {firstVessel with vessel := 2}
  ⟨{prescribed := true, vesselOperator := true},0,
    [⟨⟨2025,4,1⟩,[firstVessel,firstVessel,b],0⟩,⟨⟨2025,5,1⟩,[b],0⟩]⟩

def displayReview : Rule := rule displayTerms vesselMonths

theorem waived_month_changes_repeat_count :
    let may : DisplayMonth := ⟨⟨2025,5,1⟩,[firstVessel],0⟩
    let april : DisplayMonth := ⟨⟨2025,4,1⟩,[{firstVessel with cause := .established}],0⟩
    displayDollars vesselMonths = some (fuelCharge displayRepeat).registrationDisplay ∧
    displaySchedule 0 0 [april,may] = some 500 ∧
    displaySchedule 0 0 [{april with relatedOrPredecessor := 1},may] = some 1000 ∧
    displaySchedule 0 0 [{april with events := [{firstVessel with cause := .pending}]},may] = none ∧
    displaySchedule 0 0 [may,may] = none := by decide +kernel

/-- One initial lapse, including the first day and ending with the last missed day. -/
structure RegistrationLapse where
  trader : FuelTrader
  renewal : Bool
  missedDates : Option (Date × Date)
  cause : ReasonableCause
  deriving Repr, ToJson, FromJson

def lapseDollars (x : RegistrationLapse) : Option Nat := do
  let t ← validTrade x.trader
  let required := if x.renewal then t.mustReregister else t.registrationRequired && !x.trader.alreadyRegistered
  let charge ← unexcused (required && x.missedDates.isSome) x.cause
  if !charge then return 0
  let (first,last) ← x.missedDates
  guard (first.valid && last.valid && first.stamp ≤ last.stamp)
  return (fuelCharge {continuingDays := [civilDay last - civilDay first]}).registration

def lapseTerms (x : RegistrationLapse) : List (Norm Effect) :=
  let t := BusinessCreditsLaw.tradeRequirements x.trader
  [clause (!x.renewal && t.registrationRequired) False (.duty "Register under section 4101."),
   clause (x.renewal && (validTrade x.trader).isSome && t.mustReregister) False
     (.duty "Reregister after the ownership or asset change.")] ++
  penaltyDollars (lapseDollars x) "Valid trader percentage, inclusive missed dates or evidence on reasonable cause."

def aprilLapse : RegistrationLapse :=
  ⟨{prescribed := true},false,some (⟨2025,4,28⟩,⟨2025,5,3⟩),.notShown⟩

def registrationLapse : Rule := rule lapseTerms aprilLapse

theorem majority_change_and_cause :
    let changed (bp : Nat) : RegistrationLapse := {aprilLapse with
      trader := {alreadyRegistered := true, newMajorityOwnershipOrAssetsBps := bp}
      renewal := true}
    lapseDollars aprilLapse = some (fuelCharge displayRepeat).registration ∧
    lapseDollars (changed 5000) = some 0 ∧ lapseDollars (changed 5001) = some 15000 ∧
    lapseDollars {changed 5001 with cause := .established} = some 0 ∧
    lapseDollars {changed 5001 with cause := .pending} = none := by decide +kernel

structure ReportCorrection where
  accepted : Date
  /-- The IRS ExSTARS guidance gives 15 days for incorrect information without
      identifying the starting event. Supply the applicable start from the record. -/
  windowStart : Option Date
  deriving Repr, ToJson, FromJson

structure ExstarsReport where
  trader : FuelTrader
  month : Date
  legalHolidays : List Date := []
  firstWrittenRequestReceived : Option Date := none
  furtherExtensionGrantedThrough : Option Date := none
  /-- Effective filing date after method, postmark and acceptance rules. -/
  filed : Option Date := none
  incomplete : Bool := false
  incorrect : Bool := false
  correction : Option ReportCorrection := none
  lateCause : ReasonableCause := .notShown
  informationCause : ReasonableCause := .notShown
  deriving Repr, ToJson, FromJson

def reportDue (x : ExstarsReport) : Option Date := do
  guard (x.month.valid && x.firstWrittenRequestReceived.all Date.valid)
  let nominal := Procedure.months {x.month with day := 31} 1
  let due ← Returns.following nominal x.legalHolidays
  let automatic := x.firstWrittenRequestReceived.any (·.stamp ≤ due.stamp)
  let next := if automatic then California.Statute.plusDays 30 nominal else nominal
  match x.furtherExtensionGrantedThrough with
  | none => Returns.following next x.legalHolidays
  | some d =>
    guard (d.valid && d.stamp ≥ next.stamp)
    Returns.following d x.legalHolidays

def badInformation (x : ExstarsReport) (due : Date) : Option Bool := do
  if !(x.incomplete || x.incorrect) || x.filed.isNone then return false
  let filed ← x.filed
  match x.correction with
  | none => return true
  | some c =>
    guard (c.accepted.valid && c.accepted.stamp ≥ filed.stamp)
    if c.accepted.stamp ≤ due.stamp then return false
    if filed.stamp > due.stamp || x.incomplete then return true
    let start ← c.windowStart
    guard (start.valid && c.accepted.stamp ≥ start.stamp)
    return civilDay c.accepted - civilDay start > 15

def reportFailures (x : ExstarsReport) : Option (Bool × Bool) := do
  if !x.trader.reportRequired then return (false,false)
  let due ← reportDue x
  guard (x.filed.all Date.valid)
  let late ← unexcused (!(x.filed.any (·.stamp ≤ due.stamp))) x.lateCause
  if x.informationCause == .established then return (late,false)
  let errors ← badInformation x due
  let inaccurate ← unexcused errors x.informationCause
  return (late,inaccurate)

def facilityDollars (x : ExstarsReport) : Option Nat := do
  let (late,errors) ← reportFailures x
  return (fuelCharge {
    unexcusedAbsentReports := if late then 1 else 0
    unexcusedIncorrectReports := if errors then 1 else 0}).reports

def reportTerms (x : ExstarsReport) : List (Norm Effect) :=
  let due := reportDue x
  let both := reportFailures x
  let (late,bad) := both.getD (false,false)
  [clause ((BusinessCreditsLaw.tradeRequirements x.trader).electronicReports) False
     (.duty "File the section 4101(d) report electronically."),
   clause (x.trader.reportRequired && due.isSome) False (.date (due.getD x.month)),
   clause both.isSome False (.finding "Unexcused late or missing report" late),
   clause both.isSome False (.finding "Unexcused information failure" bad)] ++
  penaltyDollars (facilityDollars x) "Valid dates, applicable IRS correction window or evidence for a cause claim."

def marchReport : ExstarsReport :=
  {trader := {reportRequired := true, monthlyTransactions := 25}
   month := ⟨2025,3,1⟩, filed := some ⟨2025,4,30⟩}

def facilityReport : Rule := rule reportTerms marchReport

theorem two_reporting_failures_waived_individually :
    let x := {marchReport with filed := some ⟨2025,5,1⟩, incorrect := true}
    let fix (day : Nat) := {marchReport with
      incorrect := true
      correction := some ⟨⟨2025,5,day⟩,marchReport.filed⟩}
    facilityDollars marchReport = some (fuelCharge displayRepeat).reports ∧
    facilityDollars x = some 20000 ∧
    facilityDollars {x with lateCause := .established} = some 10000 ∧
    facilityDollars {x with filed := none} = some 10000 ∧
    facilityDollars (fix 15) = some 0 ∧ facilityDollars (fix 16) = some 10000 ∧
    facilityDollars {x with informationCause := .pending} = none := by decide +kernel

end TaxLaw.ReviewCorporate
