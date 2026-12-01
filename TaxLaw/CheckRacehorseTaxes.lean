import TaxLaw.HorseTax
import TaxLaw.StatutoryCheck

namespace TaxLaw.CheckRacehorseTaxes
open Lean StatutoryCheck
open California (Date)
open SpecialAssets (Base)

private def checked {X E : Type} [Repr X] [ToJson X] [FromJson X]
    [Repr E] [ToJson E] [DecidableEq E]
    (run predict : X → Outcome E) (h : ∀ x, run x = predict x) (sample : X) : Rule :=
  rule (fun x y => y = predict x) run (by intro x y; rw [h]; exact eq_comm) sample

/-! Collection of the 2025 annual tax. Times are local, with second precision.
    Calendar-day rules for deemed filing or payment must be resolved separately
    from actual receipt where they yield different instants. -/

structure Place where
  customaryQuartersJanuary1 : Option Base
  residenceJanuary1 : Base
  deriving Repr, ToJson, FromJson

def ranch : Place := ⟨some (.here "Fresno"), .outOfState⟩

def home (x : Place) := x.customaryQuartersJanuary1.getD x.residenceJanuary1

def predictHome (x : Place) : Base :=
  match x.customaryQuartersJanuary1 with
  | some ranchOrStable => ranchOrStable
  | none => x.residenceJanuary1

theorem home_answer (x : Place) :
    Outcome.ordinary (home x) = .ordinary (predictHome x) := by
  unfold home predictHome
  cases x.customaryQuartersJanuary1 <;> rfl

def homeRule := checked (fun x => .ordinary (home x))
  (fun x => .ordinary (predictHome x)) home_answer ranch

structure TaxDue where
  countyCollector : String
  determinedAndDue : Secured.Moment
  deriving Repr, ToJson, DecidableEq

def predictDue (x : Place) : Option TaxDue :=
  match predictHome x with
  | .here county => some ⟨county, ⟨⟨2025,1,1⟩,1⟩⟩
  | .outOfState => none

def dueRun (x : Place) : Outcome (Option TaxDue) :=
  .ordinary (match home x with
    | .outOfState => none
    | .here county => some ⟨county, LevyAuthority.attach 2025⟩)

theorem due_answer (x : Place) : dueRun x = .ordinary (predictDue x) := by
  have h := Outcome.ordinary.inj (home_answer x)
  unfold dueRun predictDue
  rw [h]
  cases predictHome x <;> rfl

def dueRule := checked dueRun (fun x => .ordinary (predictDue x)) due_answer ranch

inductive Office
  | closedSaturdayOpenTuesday
  | localSaturdayOpening
  | extraordinaryClosureOrRelief
  deriving Repr, ToJson, FromJson, DecidableEq

def february15 : Date := ⟨2025,2,15⟩
def thirdMonday : Date := ⟨2025,2,15 + (7 - civilDay february15 % 7) % 7⟩
def tuesday : Secured.Moment := ⟨⟨2025,2,18⟩,1020⟩
def weekendDeadline := SpecialAssets.raceDay 2025 [thirdMonday]

set_option maxRecDepth 10000 in
theorem calendar_moves_to_tuesday :
    civilDay february15 % 7 = 5 ∧ thirdMonday = ⟨2025,2,17⟩ ∧
    weekendDeadline = some tuesday := by decide +kernel

def officeQuestion := "Confirm the county opening ordinance, holiday or extension order and the applicable cutoff."

def deadlineRun (x : Office) : Outcome Secured.Moment :=
  if x != .closedSaturdayOpenTuesday then .needs officeQuestion
  else match weekendDeadline with
    | some deadline => .ordinary deadline
    | none => .needs officeQuestion

def deadlineAnswer : Office → Outcome Secured.Moment
  | .closedSaturdayOpenTuesday => .ordinary tuesday
  | _ => .needs officeQuestion

theorem deadline_agrees (x : Office) : deadlineRun x = deadlineAnswer x := by
  unfold deadlineRun
  rw [calendar_moves_to_tuesday.2.2]
  cases x <;> rfl

def deadlineRule := checked deadlineRun deadlineAnswer deadline_agrees .closedSaturdayOpenTuesday

structure Instant where
  localTime : Secured.Moment
  second : Nat
  deriving Repr, ToJson, FromJson, DecidableEq

def Instant.valid (t : Instant) :=
  t.localTime.day.valid && t.localTime.day.year ≥ 2025 && t.localTime.minute < 1440 && t.second < 60 &&
    (LevyAuthority.attach 2025).value ≤ t.localTime.value

def Instant.tick (t : Instant) := t.localTime.value * 60 + t.second

/-- The first three constructors require a signed assessor-supplied return
    and its legally effective filing time at the domicile county collector.
    An uncorrected defective or missing return uses noReturnAsOf. -/
inductive Filing
  | inPerson (time : Instant)
  | authorizedRepresentative (time : Instant)
  | mailed (time : Instant)
  | noReturnAsOf (time : Instant)
  | mailingDateOnly
  | otherCounty
  deriving Repr, ToJson, FromJson

def Filing.atOffice : Filing → Option (Bool × Instant)
  | .inPerson t | .authorizedRepresentative t | .mailed t => some (true,t)
  | .noReturnAsOf t => some (false,t)
  | _ => none

inductive Report
  | filedTimely | stillDue | filedLate | overdueUnfiled
  deriving Repr, ToJson, DecidableEq

def reporting (submitted timely : Bool) : Report :=
  if submitted then (if timely then .filedTimely else .filedLate)
  else if timely then .stillDue else .overdueUnfiled

def filingQuestion := "Establish the effective receipt or filing time of a valid BOE-571-J with the proper county collector."
def timeQuestion := "Supply a valid local date and time at or after the January 1 determination."

def filingRun (q : Office × Filing) : Outcome Report :=
  match deadlineRun q.1, q.2.atOffice with
  | .ordinary d, some (filed,t) =>
    if t.valid then .ordinary (reporting filed (decide (t.tick ≤ d.value*60)))
    else .needs timeQuestion
  | .ordinary _, none => .needs filingQuestion
  | _, _ => .needs officeQuestion

def onTime (t : Instant) :=
  t.localTime.value < tuesday.value || (t.localTime.value == tuesday.value && t.second == 0)

theorem filing_includes_cutoff (t : Instant) (h : t.valid) :
    decide (t.tick ≤ tuesday.value*60) = onTime t := by
  have s : t.second < 60 := by simp [Instant.valid] at h; omega
  have ok : t.localTime.value * 60 + t.second ≤ tuesday.value * 60 ↔
      t.localTime.value < tuesday.value ∨ t.localTime.value = tuesday.value ∧ t.second = 0 := by
    constructor <;> intro g <;> omega
  apply Bool.eq_iff_iff.mpr
  simp [onTime, Instant.tick, ok]

def filingAnswer (q : Office × Filing) : Outcome Report :=
  match q.1, q.2.atOffice with
  | .closedSaturdayOpenTuesday, some (filed,t) =>
    if !t.valid then .needs timeQuestion
    else if onTime t then .ordinary (if filed then .filedTimely else .stillDue)
    else .ordinary (if filed then .filedLate else .overdueUnfiled)
  | .closedSaturdayOpenTuesday, none => .needs filingQuestion
  | _, _ => .needs officeQuestion

theorem filing_agrees (q : Office × Filing) : filingRun q = filingAnswer q := by
  unfold filingRun filingAnswer
  rw [deadline_agrees]
  generalize q.1 = office
  generalize q.2.atOffice = f
  cases office <;> cases f <;> try rfl
  rename_i f
  rcases f with ⟨b,t⟩
  by_cases h : t.valid
  · simp only [deadlineAnswer, h, filing_includes_cutoff t h, reporting]
    cases b <;> cases onTime t <;> rfl
  · simp [h, deadlineAnswer]

def filingRule := checked filingRun filingAnswer filing_agrees
  (.closedSaturdayOpenTuesday,.inPerson ⟨tuesday,0⟩)

theorem last_second_and_mail :
    filingRun (.closedSaturdayOpenTuesday,.inPerson ⟨tuesday,0⟩) = .ordinary .filedTimely ∧
    filingRun (.closedSaturdayOpenTuesday,.authorizedRepresentative ⟨tuesday,1⟩) = .ordinary .filedLate ∧
    filingRun (.closedSaturdayOpenTuesday,.mailingDateOnly) = .needs filingQuestion := by
  simp only [filing_agrees]
  decide +kernel


inductive Payment
  | settledInFull (time : Instant)
  | whollyUnpaidAsOf (time : Instant)
  | partialOrDisputed
  deriving Repr, ToJson, FromJson

def Payment.clock : Payment → Option (Bool × Instant)
  | .settledInFull t => some (true,t)
  | .whollyUnpaidAsOf t => some (false,t)
  | .partialOrDisputed => none

structure Balance where
  taxDollars : Nat
  calendar : Office
  payment : Payment
  deriving Repr, ToJson, FromJson

def balanceQuestion := "Reconcile partial payments, unpaid penalties and any legally deemed payment date."
def boundaryQuestion := "Was tax unpaid at 5 p.m.? Confirm payment ordering at the exact instant of attachment."

/-- One percent of a dollar is a cent. Monthly increments attach to tax
    principal, never to accumulated penalties. -/
def penaltyAt (d : Secured.Moment) (x : Balance) : Outcome Nat :=
  match x.payment.clock with
  | none => .needs balanceQuestion
  | some (settled,t) =>
    if !t.valid then .needs timeQuestion
    else if settled && t.tick == d.value*60 then .needs boundaryQuestion
    else .ordinary (x.taxDollars * SpecialAssets.latePct d t.localTime)

def penaltyRun (x : Balance) : Outcome Nat :=
  if x.taxDollars == 0 then .ordinary 0 else
  match deadlineRun x.calendar with
  | .ordinary d => penaltyAt d x
  | _ => .needs officeQuestion

def monthsAfterFebruary (t : Instant) :=
  (t.localTime.day.year - 2025)*12 + t.localTime.day.month - 2

theorem six_then_monthly (t : Instant) (h : t.valid) :
    SpecialAssets.latePct tuesday t.localTime =
      if t.tick < tuesday.value*60 then 0 else 6 + monthsAfterFebruary t := by
  have s : t.second < 60 := by simp [Instant.valid] at h; omega
  have yr : 2025 ≤ t.localTime.day.year := by simp [Instant.valid] at h; omega
  unfold SpecialAssets.latePct Instant.tick
  by_cases before : t.localTime.value < tuesday.value
  · have : t.localTime.value*60+t.second < tuesday.value*60 := by omega
    simp [before,this]
  · have : ¬t.localTime.value*60+t.second < tuesday.value*60 := by omega
    rw [ite_eq_right before, ite_eq_right this]
    simp only [SpecialAssets.monthNumber,tuesday,monthsAfterFebruary]
    omega

def penaltyAnswer (x : Balance) : Outcome Nat :=
  if x.taxDollars == 0 then .ordinary 0
  else match x.calendar, x.payment.clock with
  | .closedSaturdayOpenTuesday, some (paid,t) =>
    if t.valid then
      if paid && t.tick == tuesday.value*60 then .needs boundaryQuestion
      else if t.tick < tuesday.value*60 then .ordinary 0
      else .ordinary (6*x.taxDollars + monthsAfterFebruary t*x.taxDollars)
    else .needs timeQuestion
  | .closedSaturdayOpenTuesday, none => .needs balanceQuestion
  | _, _ => .needs officeQuestion

theorem penalty_agrees (x : Balance) : penaltyRun x = penaltyAnswer x := by
  unfold penaltyRun penaltyAnswer
  rw [deadline_agrees]
  split
  · rfl
  unfold penaltyAt
  generalize x.calendar = c
  generalize x.payment.clock = submission
  cases c <;> cases submission <;> try rfl
  rename_i f
  rcases f with ⟨b,t⟩
  by_cases h : t.valid
  · simp [deadlineAnswer,h,six_then_monthly t h,Nat.mul_comm]
    split <;> simp_all
    split <;> simp [Nat.mul_add]
  · simp [deadlineAnswer,h]

def marchBill : Balance :=
  ⟨500,.closedSaturdayOpenTuesday,.settledInFull ⟨⟨⟨2025,3,1⟩,600⟩,0⟩⟩

def penaltyRule := checked penaltyRun penaltyAnswer penalty_agrees marchBill

structure ReturnFacts where
  balance : Balance
  report : Filing
  falseOrFraudulent : Bool
  intentToDefeatOrEvade : Bool
  deriving Repr, ToJson, FromJson

structure Penalties where
  paymentCents : Nat
  filingCents : Nat
  totalPenaltyCents : Nat
  deriving Repr, DecidableEq, ToJson

def combined (p f : Nat) : Penalties := ⟨p,f,p+f⟩

def bothQuestion := "Determine whether the 10% and 25% sanctions cumulate on a late fraudulent report."

def filingCharges (dollars p : Nat) (r : Report) (evasion : Bool) : Outcome Penalties :=
  let late := r == .filedLate || r == .overdueUnfiled
  let fraud := evasion && (r == .filedLate || r == .filedTimely)
  match SpecialAssets.reportPct late fraud with
  | some n => .ordinary (combined p (dollars*n))
  | none => .needs bothQuestion

def predictCharges (dollars p : Nat) (r : Report) (evasion : Bool) : Outcome Penalties :=
  match r with
  | .stillDue => .ordinary (combined p 0)
  | .overdueUnfiled => .ordinary (combined p (10*dollars))
  | .filedLate => if evasion then .needs bothQuestion else .ordinary (combined p (10*dollars))
  | .filedTimely => .ordinary (combined p (if evasion then 25*dollars else 0))

theorem charges_agree (dollars p : Nat) (r : Report) (evasion : Bool) :
    filingCharges dollars p r evasion = predictCharges dollars p r evasion := by
  cases r <;> cases evasion <;> simp [filingCharges,SpecialAssets.reportPct,predictCharges,Nat.mul_comm]

def addPenalties (f : Nat → Nat → Report → Bool → Outcome Penalties) (x : ReturnFacts)
    (payment : Outcome Nat) (report : Outcome Report) : Outcome Penalties :=
  if x.balance.taxDollars == 0 then .ordinary (combined 0 0)
  else match payment, report with
  | .ordinary p, .ordinary r =>
    f x.balance.taxDollars p r (x.falseOrFraudulent && x.intentToDefeatOrEvade)
  | .needs why, _ | _, .needs why => .needs why
  | _, _ => .outside

def totalRun (x : ReturnFacts) :=
  addPenalties filingCharges x (penaltyRun x.balance) (filingRun (x.balance.calendar,x.report))

def totalAnswer (x : ReturnFacts) :=
  addPenalties predictCharges x (penaltyAnswer x.balance) (filingAnswer (x.balance.calendar,x.report))

theorem total_agrees (x : ReturnFacts) : totalRun x = totalAnswer x := by
  have h : filingCharges = predictCharges := by funext a b c d; exact charges_agree a b c d
  simp [totalRun,totalAnswer,h,filing_agrees,penalty_agrees]

def delayedReturn : ReturnFacts := ⟨marchBill,.authorizedRepresentative ⟨tuesday,1⟩,false,false⟩
def totalRule := checked totalRun totalAnswer total_agrees delayedReturn

theorem filing_and_payment_are_separate :
    totalRun delayedReturn = .ordinary ⟨3500,5000,8500⟩ ∧
    totalRun {delayedReturn with report := .inPerson ⟨tuesday,0⟩} = .ordinary ⟨3500,0,3500⟩ ∧
    totalRun ⟨marchBill,.inPerson ⟨tuesday,0⟩,true,true⟩ = .ordinary ⟨3500,12500,16000⟩ ∧
    totalRun {delayedReturn with falseOrFraudulent := true, intentToDefeatOrEvade := true} = .needs bothQuestion := by
  simp only [total_agrees]
  decide +kernel

theorem unpaid_at_five_vs_accepted_at_five :
    penaltyRun {marchBill with payment := .whollyUnpaidAsOf ⟨tuesday,0⟩} = .ordinary 3000 ∧
    penaltyRun {marchBill with payment := .settledInFull ⟨tuesday,0⟩} = .needs boundaryQuestion := by
  simp only [penalty_agrees]
  decide +kernel

/-! Enforcement, records, and allocation. -/

inductive CollectorOpinion
  | noJeopardy
  | atRisk (determinationCents : Option Nat)
  deriving Repr, ToJson, FromJson

inductive Enforcement
  | noJeopardyDetermination
  | mustDetermineNow
  | dueAtOnceAnyLawfulMeans (amountCents : Nat) (examplesStartingAt : List Nat)
  deriving Repr, ToJson, DecidableEq

def predictJeopardy : CollectorOpinion → Enforcement
  | .noJeopardy => .noJeopardyDetermination
  | .atRisk none => .mustDetermineNow
  | .atRisk (some cents) => .dueAtOnceAnyLawfulMeans cents [2851,2901,3002,3101]

def jeopardyRun : CollectorOpinion → Outcome Enforcement
  | .noJeopardy => .ordinary .noJeopardyDetermination
  | .atRisk amount => .ordinary ((amount.map fun cents =>
      Enforcement.dueAtOnceAnyLawfulMeans cents [2851,2901,3002,3101]).getD .mustDetermineNow)

theorem jeopardy_answer (x : CollectorOpinion) : jeopardyRun x = .ordinary (predictJeopardy x) := by
  cases x with
  | noJeopardy => rfl
  | atRisk n => cases n <;> rfl

def jeopardyRule := checked jeopardyRun (fun x => .ordinary (predictJeopardy x))
  jeopardy_answer (.atRisk (some 45000))

structure Audit where
  gross2022 : Nat
  gross2023 : Nat
  gross2024 : Nat
  gross2025 : Nat
  boardRequiredUnder469 : Bool
  deriving Repr, ToJson, FromJson

inductive AuditDuty
  | discretionaryReviewOfBooksAndPayment
  | requiredAsBoardPrescribes
  | requiredWithinFiveYearsOfFirstTaxDue
  deriving Repr, ToJson, DecidableEq

def predictAudit (x : Audit) :=
  if x.gross2022 > 4000 ∧ x.gross2023 > 4000 ∧ x.gross2024 > 4000 ∧ x.gross2025 > 4000
  then AuditDuty.requiredWithinFiveYearsOfFirstTaxDue
  else if x.boardRequiredUnder469 then .requiredAsBoardPrescribes else .discretionaryReviewOfBooksAndPayment

def auditRun (x : Audit) : Outcome AuditDuty :=
  .ordinary (if [x.gross2022,x.gross2023,x.gross2024,x.gross2025].all (· > 4000) then
    .requiredWithinFiveYearsOfFirstTaxDue
    else if x.boardRequiredUnder469 then .requiredAsBoardPrescribes else .discretionaryReviewOfBooksAndPayment)

theorem audit_answer (x : Audit) : auditRun x = .ordinary (predictAudit x) := by
  simp [auditRun, predictAudit]

def auditRule := checked auditRun (fun x => .ordinary (predictAudit x)) audit_answer
  ⟨5000,4500,4700,4001,false⟩

theorem audit_threshold_is_strict :
    auditRun ⟨5000,4500,4700,4000,false⟩ = .ordinary .discretionaryReviewOfBooksAndPayment ∧
    auditRun ⟨5000,4500,4700,4001,false⟩ = .ordinary .requiredWithinFiveYearsOfFirstTaxDue :=
  by decide +kernel

def maturity := Procedure.months (LevyAuthority.attach 2025).day 60

theorem fifth_anniversary : maturity = ⟨2030,1,1⟩ := by decide +kernel

/-- The date of later imposition does not restart the penalty clock. -/
inductive Imposition
  | withinFiveYearsPenaltiesFrom5763
  | outsideOrdinaryPeriod
  deriving Repr, ToJson, DecidableEq

def anniversaryQuestion := "Resolve holiday extension of the authority to impose the tax after the fifth anniversary."

def impositionRun (d : Date) : Outcome Imposition :=
  if !d.valid then .needs timeQuestion
  else if (LevyAuthority.attach 2025).day.stamp ≤ d.stamp && d.stamp ≤ maturity.stamp
  then .ordinary .withinFiveYearsPenaltiesFrom5763
  else if d.stamp == 20300102 then .needs anniversaryQuestion else .ordinary .outsideOrdinaryPeriod

def impositionAnswer (d : Date) : Outcome Imposition :=
  if !d.valid then .needs timeQuestion
  else if d.stamp = 20300102 then .needs anniversaryQuestion
  else if d.stamp < 20250101 ∨ d.stamp > 20300101 then .ordinary .outsideOrdinaryPeriod
  else .ordinary .withinFiveYearsPenaltiesFrom5763

theorem imposition_agrees (d : Date) : impositionRun d = impositionAnswer d := by
  unfold impositionRun impositionAnswer
  rw [fifth_anniversary]
  simp only [LevyAuthority.attach,Date.stamp]
  grind

def impositionRule := checked impositionRun impositionAnswer imposition_agrees ⟨2029,11,1⟩

inductive Venue
  | principalCaliforniaBusiness | principalCaliforniaLocation | principalCaliforniaAddress
  | elsewhere
  deriving Repr, ToJson, FromJson, DecidableEq

structure Records where
  requestedByAssessor : Bool
  venue : Venue
  mutuallyAgreed : Bool
  trueCopyAvailable : Bool
  coversNumberTypesAndDaysInEachCounty : Bool
  deriving Repr, ToJson, FromJson

structure RecordDuty where
  retainUntilAnniversary : Date
  mustProduceCopy : Bool
  compliedWithRequest : Option Bool
  deriving Repr, ToJson, DecidableEq

def recordsRun (x : Records) : Outcome RecordDuty :=
  let place := x.venue != .elsewhere || x.mutuallyAgreed
  let met := place && x.trueCopyAvailable && x.coversNumberTypesAndDaysInEachCounty
  .ordinary ⟨maturity,x.requestedByAssessor,if x.requestedByAssessor then some met else none⟩

def predictRecords (x : Records) : RecordDuty :=
  let provided := decide (x.trueCopyAvailable ∧ x.coversNumberTypesAndDaysInEachCounty ∧
    (x.mutuallyAgreed ∨ x.venue = .principalCaliforniaAddress ∨
     x.venue = .principalCaliforniaLocation ∨ x.venue = .principalCaliforniaBusiness))
  if x.requestedByAssessor then ⟨⟨2030,1,1⟩,true,some provided⟩ else ⟨⟨2030,1,1⟩,false,none⟩

theorem records_answer (x : Records) : recordsRun x = .ordinary (predictRecords x) := by
  unfold recordsRun predictRecords
  rw [fifth_anniversary]
  rcases x with ⟨r,v,a,c,k⟩
  cases r <;> cases v <;> cases a <;> cases c <;> cases k <;> decide

def recordsRule := checked recordsRun (fun x => .ordinary (predictRecords x)) records_answer
  ⟨true,.elsewhere,true,true,true⟩

inductive BoardAction
  | makeNecessaryReasonableRules | makeNecessaryReasonableRegulations | prepareNecessaryForms
  deriving Repr, ToJson, DecidableEq

def predictBoard (_ : Unit) : List BoardAction :=
  [.makeNecessaryReasonableRules,.makeNecessaryReasonableRegulations,.prepareNecessaryForms]

def boardRun (_ : Unit) : Outcome (List BoardAction) :=
  .ordinary ([.makeNecessaryReasonableRules,.makeNecessaryReasonableRegulations] ++ [.prepareNecessaryForms])

theorem board_answer (u : Unit) : boardRun u = .ordinary (predictBoard u) := rfl

def boardRule := checked boardRun (fun x => .ordinary (predictBoard x)) board_answer ()

structure PaidRow where
  filingCounty : String
  beneficiaryCountyOnReport : String
  taxPaidCents : Nat
  deriving Repr, ToJson, FromJson

inductive Transfer
  | noneRequired
  | auditorRemitsWithCopyFor5790 (county : String) (cents : Nat)
  deriving Repr, ToJson, DecidableEq

def transferRun (x : PaidRow) : Outcome Transfer :=
  .ordinary (if x.filingCounty != x.beneficiaryCountyOnReport && x.taxPaidCents > 0
    then .auditorRemitsWithCopyFor5790 x.beneficiaryCountyOnReport x.taxPaidCents else .noneRequired)

def predictTransfer (x : PaidRow) : Transfer :=
  if x.taxPaidCents = 0 ∨ x.beneficiaryCountyOnReport = x.filingCounty then .noneRequired
  else .auditorRemitsWithCopyFor5790 x.beneficiaryCountyOnReport x.taxPaidCents

theorem transfer_answer (x : PaidRow) : transferRun x = .ordinary (predictTransfer x) := by
  unfold transferRun predictTransfer
  grind

def transferRule := checked transferRun (fun x => .ordinary (predictTransfer x)) transfer_answer
  ⟨"Fresno","Kings",50000⟩

inductive Districts
  | noDistrict | elementaryAndHigh | oneOrMoreOther
  deriving Repr, ToJson, FromJson, DecidableEq

structure Proceeds where
  taxCents : Nat
  interestCents : Nat
  penaltyCents : Nat
  insideCity : Bool
  districts : Districts
  deriving Repr, ToJson, FromJson

def Proceeds.total (x : Proceeds) := x.taxCents+x.interestCents+x.penaltyCents

/-- Exact twelfths of one cent. The county auditor specifies how to
    distribute the pooled share and implement fair rounding. -/
structure Shares where
  city : Nat
  county : Nat
  elementary : Nat
  highSchool : Nat
  schoolDistrictPool : Nat
  deriving Repr, DecidableEq, ToJson

def districtQuestion := "No school district at domicile. Establish authority for allocation."

def allocationRun (x : Proceeds) : Outcome Shares :=
  let p := SpecialAssets.schools x.insideCity x.total
  match x.districts with
  | .noDistrict => .needs districtQuestion
  | .elementaryAndHigh => .ordinary ⟨p.city,p.county,p.elementary,p.high,0⟩
  | .oneOrMoreOther => .ordinary ⟨p.city,p.county,0,0,p.elementary+p.high⟩

def allocationAnswer (x : Proceeds) : Outcome Shares :=
  let n := 12*x.total
  let share := n / (if x.insideCity then 3 else 2)
  let city := if x.insideCity then share else 0
  match x.districts with
  | .noDistrict => .needs districtQuestion
  | .oneOrMoreOther => .ordinary ⟨city,share,0,0,share⟩
  | .elementaryAndHigh => .ordinary ⟨city,share,share/2,share/2,0⟩

theorem allocation_agrees (x : Proceeds) : allocationRun x = allocationAnswer x := by
  unfold allocationRun allocationAnswer
  cases x.insideCity <;> cases x.districts <;> simp [SpecialAssets.schools] <;> omega

theorem allocated_once (x : Proceeds) (s : Shares) (h : allocationRun x = .ordinary s) :
    s.city+s.county+s.elementary+s.highSchool+s.schoolDistrictPool = 12*x.total := by
  unfold allocationRun at h
  have k := (SpecialAssets.conserve x.insideCity x.total).1
  cases district : x.districts <;> simp [district] at h <;> subst s <;> simp <;> omega

def allocationRule := checked allocationRun allocationAnswer allocation_agrees
  ⟨50000,0,8500,true,.elementaryAndHigh⟩

/-! Statutory terms. The two previous calendar years are 2023 and 2024.
    A win in a contributed-purse race or a recognized all-invitation stakes
    race is recorded as such only if it occurred before determination. -/

inductive Intent
  | uniformInLieuTaxToRetainHorses (yearsBeforeActivityRequired : Nat)
  deriving Repr, ToJson, DecidableEq

def policyRun (arabian : Bool) : Outcome Intent :=
  .ordinary (.uniformInLieuTaxToRetainHorses (3 + if arabian then 1 else 0))

def predictPolicy (arabian : Bool) : Intent :=
  .uniformInLieuTaxToRetainHorses (if arabian then 4 else 3)

theorem policy_answer (arabian : Bool) : policyRun arabian = .ordinary (predictPolicy arabian) := by
  cases arabian <;> rfl

def policyRule := checked policyRun (fun a => .ordinary (predictPolicy a)) policy_answer true

structure TermUse where
  inDivisionOnePartTwelve : Bool
  contextRequiresDifferentMeaning : Bool
  deriving Repr, ToJson, FromJson

def termsRun (x : TermUse) : Outcome Bool :=
  .ordinary (x.inDivisionOnePartTwelve && !x.contextRequiresDifferentMeaning)

def predictTerms (x : TermUse) :=
  if x.contextRequiresDifferentMeaning then false else x.inDivisionOnePartTwelve

theorem terms_answer (x : TermUse) : termsRun x = .ordinary (predictTerms x) := by
  unfold termsRun predictTerms
  cases x.contextRequiresDifferentMeaning <;> simp

def termsRule := checked termsRun (fun x => .ordinary (predictTerms x)) terms_answer ⟨true,false⟩

inductive Capacity
  | owner | ownersAgent | otherClaimant | otherPossessor | otherController | other
  deriving Repr, ToJson, FromJson, DecidableEq

structure OwnerResult where
  treatedAsOwner : Bool
  mustIdentifyOwnerOrAgentAndAddress : Bool
  deriving Repr, ToJson, DecidableEq

def ownerRun (q : Capacity × Bool) : Outcome OwnerResult :=
  let named := q.1 == .owner || q.1 == .ownersAgent
  .ordinary ⟨named, !named && q.1 != .other && q.2⟩

def predictOwner (q : Capacity × Bool) : OwnerResult :=
  match q.1 with
  | .owner | .ownersAgent => ⟨true,false⟩
  | .otherClaimant | .otherPossessor | .otherController => ⟨false,q.2⟩
  | .other => ⟨false,false⟩

theorem owner_answer (x : Capacity × Bool) : ownerRun x = .ordinary (predictOwner x) := by
  rcases x with ⟨c,b⟩
  cases c <;> cases b <;> rfl

def ownerRule := checked ownerRun (fun x => .ordinary (predictOwner x)) owner_answer (.otherPossessor,true)

def yearRun (previous : Bool) (_ : Unit) : Outcome (Date × Date) :=
  let year := 2025 - if previous then 1 else 0
  .ordinary ((LevyAuthority.attach year).day,⟨year,12,31⟩)

def predictYear (previous : Bool) (_ : Unit) : Date × Date :=
  if previous then (⟨2024,1,1⟩,⟨2024,12,31⟩) else (⟨2025,1,1⟩,⟨2025,12,31⟩)

theorem year_answer (previous : Bool) (u : Unit) :
    yearRun previous u = .ordinary (predictYear previous u) := by
  cases previous <;> rfl

def yearRule (previous : Bool) := checked (yearRun previous)
  (fun x => .ordinary (predictYear previous x)) (year_answer previous) ()

def liveRun (wholeDays : Nat) : Outcome Bool := .ordinary (SpecialAssets.producing true wholeDays)
def predictLive (wholeDays : Nat) := decide (wholeDays > 2)

theorem live_answer (n : Nat) : liveRun n = .ordinary (predictLive n) := by
  simp [liveRun,SpecialAssets.producing,predictLive]
  omega

def liveRule := checked liveRun (fun x => .ordinary (predictLive x)) live_answer 3

structure Charge where
  chargedByStallionOwner : Bool
  forMatingStallionToBroodmare : Bool
  cents : Nat
  deriving Repr, ToJson, FromJson

def feeRun (q : Charge) : Outcome (Option Nat) :=
  .ordinary (if q.chargedByStallionOwner && q.forMatingStallionToBroodmare then some q.cents else none)

def predictFee (q : Charge) :=
  if q.forMatingStallionToBroodmare then
    (if q.chargedByStallionOwner then some q.cents else none) else none

theorem fee_answer (q : Charge) : feeRun q = .ordinary (predictFee q) := by
  unfold feeRun predictFee
  cases q.forMatingStallionToBroodmare <;> cases q.chargedByStallionOwner <;> rfl

def feeRule := checked feeRun (fun x => .ordinary (predictFee x)) fee_answer ⟨true,true,500000⟩

inductive Registration
  | registeredWithRecognizedAgency | eligibleToRegister | neither
  deriving Repr, ToJson, FromJson, DecidableEq

inductive Won
  | noneQualifying | nominationFeePurse | entryFeePurse | startingFeePurse | recognizedAllInvited
  deriving Repr, ToJson, FromJson, DecidableEq

/-- Services for producing racehorses. Male counts are distinct across
    both years combined. Only registered encounters enter Rule 1046(a). -/
inductive Breeding
  | male (registeredMares otherBroodmares : Nat)
  | mare (bredToRegisteredMale : Bool) (longestFoalLifeDays2024 : Nat)
  | other
  deriving Repr, ToJson, FromJson

structure Animal where
  foaledYear : Nat
  living : Bool
  mayRaceOrProduceEligibleProgenyInCalifornia : Bool
  registration : Registration
  arabian : Bool
  pariMutuelRace2024 : Bool
  pariMutuelRace2023 : Bool
  breeding : Breeding
  mareWin : Won
  racehorseOffspringWin : Won
  foaledByRacehorseMare : Bool
  damWin : Won
  damsRacehorseOffspringWin : Won
  deriving Repr, ToJson, FromJson

def Animal.age (x : Animal) := 2025-x.foaledYear

def Animal.services (x : Animal) :=
  match x.breeding with
  | .male registered others => registered+others
  | _ => 0

def Animal.foalDays (x : Animal) :=
  match x.breeding with
  | .mare _ days => days
  | _ => 0

def Animal.isMare (x : Animal) :=
  match x.breeding with
  | .mare .. => true
  | _ => false

def Animal.stakesDam (x : Animal) :=
  x.foaledByRacehorseMare && (x.damWin != .noneQualifying || x.damsRacehorseOffspringWin != .noneQualifying)

def Animal.history (x : Animal) : SpecialAssets.History :=
  let registered := x.registration == .registeredWithRecognizedAgency
  let services := match x.breeding with
    | .male count _ => if registered then count else 0
    | _ => 0
  let bred := match x.breeding with
    | .mare paired _ => registered && paired
    | _ => false
  let eligible := x.living && x.foaledYear > 0 && x.foaledYear ≤ 2025 &&
    x.mayRaceOrProduceEligibleProgenyInCalifornia && x.registration != .neither
  ⟨eligible,x.age,x.arabian,x.pariMutuelRace2024,x.pariMutuelRace2023,bred,services,
    x.foaledByRacehorseMare,false,none,.outOfState⟩

def inScope (h : SpecialAssets.History) :=
  let older := h.ageJanuary > (if h.arabian then 4 else 3)
  let noRaces := !h.enteredLastYear && !h.enteredYearBefore
  let noBreeding := !h.registeredMareBredToRegisteredMale && h.registeredMaleDifferentMares < 3
  h.livingEligibleRegisteredOrRegistrable && !(older && noRaces && noBreeding)

theorem either_activity_suffices (h : SpecialAssets.History) :
    SpecialAssets.racehorse h = inScope h := by
  apply Bool.eq_iff_iff.mpr
  simp [SpecialAssets.racehorse, SpecialAssets.recent, inScope]
  grind

inductive Trait
  | racehorse | stallion | producing | nonproducing | stakesWinning | stakesProducing
  | stakesYoung | yearling | foal | active | nonactive | exemptFoal

def classRun (k : Trait) (x : Animal) : Outcome Bool :=
  let answer := match k with
    | .racehorse => true
    | .stallion => decide (x.services ≥ 3)
    | .producing => SpecialAssets.producing x.isMare x.foalDays
    | .nonproducing => x.isMare && !SpecialAssets.producing x.isMare x.foalDays
    | .stakesWinning => x.isMare && x.mareWin != .noneQualifying
    | .stakesProducing => x.isMare && x.racehorseOffspringWin != .noneQualifying
    | .stakesYoung => SpecialAssets.youngStakes x.age x.stakesDam
    | .yearling => x.foaledYear+1 == 2025
    | .foal => x.foaledYear == 2025
    | .active => x.pariMutuelRace2024
    | .nonactive => x.age > 3 && !x.pariMutuelRace2024
    | .exemptFoal => x.foaledYear == 2025 && x.foaledByRacehorseMare
  .ordinary (SpecialAssets.racehorse x.history && answer)

def predictClass (k : Trait) (x : Animal) : Bool :=
  if !(inScope x.history) then false else
  match k with
  | .racehorse => true
  | .stallion => decide (x.services > 2)
  | .producing => predictLive x.foalDays && x.isMare
  | .nonproducing => x.foalDays < 3 && x.isMare
  | .stakesWinning => !(x.mareWin == .noneQualifying) && x.isMare
  | .stakesProducing => !(x.racehorseOffspringWin == .noneQualifying) && x.isMare
  | .stakesYoung => x.stakesDam && (x.age == 1 || x.age == 2 || x.age == 3)
  | .yearling => x.foaledYear == 2024
  | .foal => x.foaledYear == 2025
  | .active => x.pariMutuelRace2024
  | .nonactive => !x.pariMutuelRace2024 && x.age ≥ 4
  | .exemptFoal => x.foaledByRacehorseMare && x.foaledYear == 2025

theorem class_answer (k : Trait) (x : Animal) :
    classRun k x = .ordinary (predictClass k x) := by
  unfold classRun predictClass
  rw [either_activity_suffices]
  cases inScope x.history <;> simp
  cases k <;> simp [SpecialAssets.youngStakes, SpecialAssets.producing, predictLive] <;> grind

def racer : Animal :=
  {foaledYear := 2013, living := true, mayRaceOrProduceEligibleProgenyInCalifornia := true,
   registration := .registeredWithRecognizedAgency, arabian := false, pariMutuelRace2024 := true,
   pariMutuelRace2023 := false, breeding := .male 3 0, foaledByRacehorseMare := true,
   mareWin := .noneQualifying, racehorseOffspringWin := .noneQualifying,
   damWin := .noneQualifying, damsRacehorseOffspringWin := .noneQualifying}

def yearling : Animal :=
  {racer with foaledYear := 2024, pariMutuelRace2024 := false, breeding := .other, damWin := .entryFeePurse}

def exampleOf : Trait → Animal
  | .yearling | .stakesYoung => yearling
  | .foal | .exemptFoal => {yearling with foaledYear := 2025}
  | .producing | .stakesWinning => {racer with breeding := .mare true 3, mareWin := .recognizedAllInvited}
  | .stakesProducing | .nonproducing =>
    {racer with breeding := .mare true 2, racehorseOffspringWin := .startingFeePurse}
  | .nonactive => {racer with pariMutuelRace2024 := false}
  | _ => racer

def classRule (k : Trait) := checked (classRun k)
  (fun x => .ordinary (predictClass k x)) (class_answer k) (exampleOf k)

/-! Rate selection. Distinguish actual fees from open-market comparables
    for a stallion used exclusively for the owner's mares. -/

inductive Fees
  | chargedIn2024 (cents : List Nat)
  | ownMaresOnly (comparableFeesIn2024Cents : List Nat)
  deriving Repr, ToJson, FromJson

def Fees.quotes : Fees → List Nat
  | .chargedIn2024 xs | .ownMaresOnly xs => xs

def priceQuestion := "Establish 2024 charges, or comparable open-market fees for exclusive use on the owner's mares."

def highestRun (f : Fees) : Outcome Nat :=
  if f.quotes.isEmpty then .needs priceQuestion else .ordinary (SpecialAssets.peak f.quotes)

def highestAnswer (f : Fees) : Outcome Nat :=
  match f.quotes with
  | [] => .needs priceQuestion
  | a :: rest => .ordinary (max a (rest.foldr max 0))

theorem highest_fold (xs : List Nat) (acc : Nat) :
    xs.foldl max acc = max acc (xs.foldr max 0) := by
  induction xs generalizing acc with
  | nil => simp
  | cons a rest ih => simp [ih,Nat.max_assoc]

theorem highest_agrees (f : Fees) : highestRun f = highestAnswer f := by
  unfold highestRun highestAnswer
  cases f.quotes <;> simp [SpecialAssets.peak,highest_fold]

def highestRule := checked highestRun highestAnswer highest_agrees (.ownMaresOnly [500000,300000])

structure Ownership where
  animal : Animal
  place : Place
  heldAtDetermination : Bool
  forCommercialPurpose : Bool
  asInvestment : Bool
  heldOrUsedInTradeProfessionOrBusiness : Bool
  deriving Repr, ToJson, FromJson

def Ownership.history (x : Ownership) : SpecialAssets.History :=
  { x.animal.history with
    bornToRacehorseMare := x.animal.foaledByRacehorseMare && SpecialAssets.racehorse x.animal.history
    petExempt := !x.forCommercialPurpose && !x.asInvestment && !x.heldOrUsedInTradeProfessionOrBusiness
    januaryQuarters := x.place.customaryQuartersJanuary1
    ownerResidence := x.place.residenceJanuary1 }

def predictSystem (h : SpecialAssets.History) : SpecialAssets.TaxSystem :=
  if h.petExempt ∨ (h.bornToRacehorseMare ∧ h.ageJanuary = 0) then .exemptBoth
  else if inScope h then
    match SpecialAssets.domicile h with
    | .here _ => .inLieu
    | .outOfState => .notDomiciled
  else .otherExemptionsOrAdValorem

theorem system_result (h : SpecialAssets.History) : SpecialAssets.system h = predictSystem h := by
  unfold SpecialAssets.system predictSystem SpecialAssets.foal
  rw [either_activity_suffices]
  cases SpecialAssets.domicile h <;> grind

def systemRun (x : Ownership) : Outcome SpecialAssets.TaxSystem :=
  if x.heldAtDetermination then .ordinary (SpecialAssets.system x.history) else .outside

def systemAnswer (x : Ownership) : Outcome SpecialAssets.TaxSystem :=
  if !x.heldAtDetermination then .outside else .ordinary (predictSystem x.history)

theorem owner_system (x : Ownership) : systemRun x = systemAnswer x := by
  unfold systemRun systemAnswer
  rw [system_result]
  cases x.heldAtDetermination <;> rfl

def owned : Ownership := ⟨racer,ranch,true,true,false,true⟩
def systemRule := checked systemRun systemAnswer owner_system owned

structure RateFacts where
  ownership : Ownership
  fees : Fees
  grossRacingDollars2024 : Nat
  deriving Repr, ToJson, FromJson

def RateFacts.horse (x : RateFacts) : SpecialAssets.Horse :=
  let a := x.ownership.animal
  ⟨x.ownership.history,true,a.services,x.fees.quotes,a.isMare,a.foalDays,
   a.mareWin != .noneQualifying,a.racehorseOffspringWin != .noneQualifying,a.stakesDam,100*x.grossRacingDollars2024⟩

def stallionTable (age dollars : Nat) :=
  let row : Nat × Nat :=
    if dollars < 1000 then (75,50)
    else if dollars < 1500 then (100,65)
    else if dollars < 3000 then (150,100)
    else if dollars < 5000 then (300,200)
    else if dollars < 7500 then (500,330)
    else if dollars < 10000 then (750,500)
    else (1000,650)
  if age < 13 then row.1 else row.2

def broodmareTable (age days : Nat) (winner producer : Bool) :=
  let row : Nat × Nat :=
    if producer then (75,50)
    else if days < 3 then (if winner then (35,25) else (20,12))
    else if winner then (75,50) else (40,28)
  if age < 13 then row.1 else row.2

def activeTable (dollars : Nat) :=
  if dollars < 25000 then 40
  else if dollars < 50000 then 60
  else if dollars < 100000 then 100 else 150

theorem all_stallion_rates (age dollars : Nat) :
    SpecialAssets.studRate age dollars = stallionTable age dollars := by
  simp only [SpecialAssets.studRate,SpecialAssets.ageRow,stallionTable]
  grind

theorem all_broodmare_rates (age days : Nat) (winner producer : Bool) :
    SpecialAssets.broodRate age days winner producer = broodmareTable age days winner producer := by
  simp only [SpecialAssets.broodRate,SpecialAssets.ageRow,broodmareTable]
  grind

theorem all_active_rates (n : Nat) :
    SpecialAssets.activeRate n = activeTable n := by
  unfold SpecialAssets.activeRate activeTable
  grind

def asBreeder (h : SpecialAssets.Horse) :=
  if h.differentMaresForRacing < 3 then
    if h.broodmare then broodmareTable h.history.ageJanuary h.longestPriorFoalLifeDays h.wonStakes h.bredWinner
    else 0
  else stallionTable h.history.ageJanuary ((h.priorStudFeesCents.foldr max 0)/100)

def residualRate (h : SpecialAssets.Horse) :=
  if h.stakesDam ∧ 1 ≤ h.history.ageJanuary ∧ h.history.ageJanuary ≤ 3 then 35 else 20

def asRunnerOrOther (h : SpecialAssets.Horse) :=
  if h.history.enteredLastYear then activeTable (h.grossPriorRacingCents/100)
  else if !h.broodmare && h.differentMaresForRacing < 3 then residualRate h else 0

theorem schedule_rates (h : SpecialAssets.Horse) :
    SpecialAssets.breedingTax h = asBreeder h ∧ SpecialAssets.racingTax h = asRunnerOrOther h := by
  simp only [SpecialAssets.breedingTax, SpecialAssets.racingTax, asBreeder, asRunnerOrOther,
    all_stallion_rates, all_broodmare_rates, all_active_rates, SpecialAssets.peak,highest_fold,
    SpecialAssets.youngStakes, residualRate]
  constructor <;> grind

def residualQuestion := "Check whether both the breeding and OTHER schedules apply under the BOE-571-J higher-rate instruction."

def charged (h : SpecialAssets.Horse) (route : Outcome SpecialAssets.TaxSystem)
    (breeding racing total : Nat) : Outcome Nat :=
  match route with
  | .ordinary .exemptBoth => .special 0
  | .ordinary .inLieu =>
    if h.history.ageJanuary == 0 then .needs "Establish birth, ownership at 12:01 and the foal exemption."
    else if h.differentMaresForRacing ≥ 3 && h.priorStudFeesCents.isEmpty then .needs priceQuestion
    else if h.broodmare && !h.history.enteredLastYear && breeding < residualRate h then .needs residualQuestion
    else if breeding > 0 && racing > 0 then .special total
    else .ordinary total
  | _ => .outside

def amountRun (x : RateFacts) : Outcome Nat :=
  let h := x.horse
  let b := SpecialAssets.breedingTax h
  let r := SpecialAssets.racingTax h
  charged h (systemRun x.ownership) b r (max b r)

def amountAnswer (x : RateFacts) : Outcome Nat :=
  let h := x.horse
  let b := asBreeder h
  let r := asRunnerOrOther h
  charged h (systemAnswer x.ownership) b r (if r < b then b else r)

theorem schedule_agrees (x : RateFacts) : amountRun x = amountAnswer x := by
  simp only [amountRun,amountAnswer,owner_system,(schedule_rates x.horse).1,(schedule_rates x.horse).2]
  congr 1
  split <;> omega

def halfMillionCents : RateFacts := ⟨owned,.ownMaresOnly [300000,500000],100000⟩
def amountRule := checked amountRun amountAnswer schedule_agrees halfMillionCents

/-- Pass the per-horse levy to the 2025 return. A missing fee must not
    disappear as a zero tax or an invented lowest fee tier. -/
def onReturn (x : RateFacts) (calendar : Office) (file : Filing) (pay : Payment)
    (falseReport intent : Bool) : Outcome Penalties :=
  match amountRun x with
  | .ordinary n | .special n => totalRun ⟨⟨n,calendar,pay⟩,file,falseReport,intent⟩
  | .outside => .outside
  | .needs why => .needs why

theorem one_tax_even_if_breeding_and_racing :
    amountRun halfMillionCents = .special 500 ∧
    amountRun {halfMillionCents with ownership := {owned with animal := {racer with foaledYear := 2012}}}
      = .special 330 ∧
    amountRun {halfMillionCents with fees := .ownMaresOnly []} = .needs priceQuestion :=
  by decide +kernel

theorem charge_also_determines_filing_penalties :
    onReturn halfMillionCents .closedSaturdayOpenTuesday delayedReturn.report marchBill.payment false false =
      .ordinary ⟨3500,5000,8500⟩ := by
  unfold onReturn
  rw [one_tax_even_if_breeding_and_racing.1]
  exact filing_and_payment_are_separate.1

theorem arabian_and_single_activity :
    let idle := {yearling with foaledYear := 2021}
    classRun .racehorse idle = .ordinary false ∧
    classRun .nonactive {idle with arabian := true} = .ordinary true ∧
    classRun .racehorse {idle with pariMutuelRace2023 := true} = .ordinary true ∧
    classRun .racehorse {idle with breeding := .mare true 0} = .ordinary true :=
  by decide +kernel

theorem mare_with_two_possible_rates :
    let mare := {racer with foaledYear := 2012, pariMutuelRace2024 := false, breeding := .mare true 0}
    let tax : RateFacts := ⟨{owned with animal := mare},.chargedIn2024 [],0⟩
    asBreeder tax.horse = 12 ∧ residualRate tax.horse = 20 ∧ amountRun tax = .needs residualQuestion :=
  by decide +kernel

theorem foal_exemption_depends_on_dam :
    classRun .exemptFoal (exampleOf .foal) = .ordinary true ∧
    classRun .exemptFoal {(exampleOf .foal) with foaledByRacehorseMare := false} = .ordinary false :=
  by decide +kernel
end TaxLaw.CheckRacehorseTaxes
