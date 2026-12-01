import TaxLaw.CheckFederalRollover
import TaxLaw.StateGains

namespace TaxLaw.CheckFederalHistoricalTerm
open Lean StatutoryCheck
open California (Date)

-- This input is a literal reference in Part 10 or 11 of the California
-- code. Apply the substitution once, never to the resulting number.
structure Citation where
  printed : Nat
  deriving Repr, ToJson, FromJson

structure Target where
  federalParagraph : Nat
  deletedIn2014 : Bool
  deriving Repr, DecidableEq, ToJson

def calNumber (x : Citation) : Outcome Target :=
  let printed := x.printed
  if printed < 4 || printed > 16 then .outside else
    let target := Assets.number1223 20250101 printed
    .special ⟨target, target == 6 || target == 8⟩

def calText (x : Citation) (y : Outcome Target) : Prop :=
  let printed := x.printed
  if 4 ≤ printed ∧ printed ≤ 16 then
    ∃ n, n + 1 = printed ∧ y = .special ⟨n, decide (printed = 7 ∨ printed = 9)⟩
  else y = .outside

theorem number_agrees (x : Citation) (y : Outcome Target) :
    calNumber x = y ↔ calText x y := by
  obtain ⟨raw⟩ := x
  by_cases h : 4 ≤ raw ∧ raw ≤ 16
  · have label : ((raw - 1 == 6) || (raw - 1 == 8)) = decide (raw = 7 ∨ raw = 9) := by
      apply Bool.eq_iff_iff.mpr
      simp
    simp [calNumber,Assets.number1223,calText,h.1,h.2,label]
    grind
  · simp [calNumber,calText,h]; grind

def literal := rule calText calNumber number_agrees ⟨6⟩

theorem two_lists :
    calNumber ⟨6⟩ = .special ⟨5,false⟩ ∧ calNumber ⟨7⟩ = .special ⟨6,true⟩ ∧
    calNumber ⟨8⟩ = .special ⟨7,false⟩ ∧ calNumber ⟨9⟩ = .special ⟨8,true⟩ ∧
    calNumber ⟨16⟩ = .special ⟨15,false⟩ ∧ calNumber ⟨17⟩ = .outside := by decide +kernel

inductive Exchange where
  | direct | converted1033 | distributed355 | related356
  deriving Repr, ToJson, FromJson

inductive Basis where
  | independent | substitutedPart | substitutedWhole
  deriving Repr, DecidableEq, ToJson, FromJson

inductive Property where
  | capital | trade1231 | other
  deriving Repr, DecidableEq, ToJson, FromJson

inductive Purpose where
  | holdingForDisposition | empowerment1202a2 | activeBusiness1202c2A
  | qualifyFor1045 | inventory735a2
  deriving Repr, DecidableEq, ToJson, FromJson

-- The monetary fields refer to the same specific unit or homogeneous
-- portion of a lot. A new lot is needed for a different tracing result.
inductive Source where
  | purchase
  | exchange (form : Exchange) (basis : Basis) (givenUp : Property)
  | fromPriorHolder (basis : Basis)
  | repurchase (disallowed1091Cents : Nat)
  | distributedSharesOrRights (basis307 : Bool)
  | taxableStockDividend
  | subscriptionExercised
  | delivery (security1234BElseCommodity subjectTo1256 : Bool) (contract : Property)
  | fromDecedent (death : Date) (basis1014 : Bool)
  | transfer1040 (death : Date) (buyerQualified2032Ae1 : Bool)
  | replacement1042 (deferredCents : Nat)
  | divestiture1043 (deferredCents : Nat)
  | reinvestment1045 (deferredCents : Nat)
  | oldZone1397B (deferredCents : Nat)
  | partnershipDistribution
  deriving Repr, ToJson, FromJson

def Source.death : Source → Option Date
  | .fromDecedent d _ | .transfer1040 d _ => some d
  | _ => none

structure Prior where
  acquired : Date
  transferred : Date
  interveningDaysNotHeld : Nat
  deriving Repr, ToJson, FromJson

structure Sale where
  acquired : Date
  sold : Date
  source : Source
  purpose : Purpose
  prior : Option Prior
  deriving Repr, ToJson, FromJson

def event (x : Sale) : Assets.HoldingEvent :=
  if x.purpose == .qualifyFor1045 then .other else
  match x.source with
  | .purchase | .taxableStockDividend => .other
  | .exchange _ b p => .exchangeIncluding1033or355 (b != .independent) (p != .other)
  | .fromPriorHolder b => .referenceToOtherPerson (b != .independent)
  | .repurchase n => .wash (n != 0)
  | .distributedSharesOrRights b => .distribution b
  | .subscriptionExercised => .exerciseRight x.acquired
  | .delivery _ mtm p => .futuresCommodityOrSecurities true (p == .capital) mtm
  | .fromDecedent d b => .death b (x.sold.stamp ≤ (Procedure.months d 12).stamp)
  | .transfer1040 d h => .transfer1040 h (x.sold.stamp ≤ (Procedure.months d 12).stamp)
  | .replacement1042 n | .divestiture1043 n => .replacement1042or1043 (n > 0)
  | .reinvestment1045 n | .oldZone1397B n =>
    .replacement1045or1397B (n > 0) (x.purpose == .empowerment1202a2 || x.purpose == .activeBusiness1202c2A)
  | .partnershipDistribution => if x.purpose == .inventory735a2 then .other else .partnership

def statutoryTime (x : Sale) : Assets.HoldingEffect :=
  if x.purpose = .qualifyFor1045 then .noSpecialTreatment else
  match x.source with
  | .purchase | .taxableStockDividend => .noSpecialTreatment
  | .exchange _ b p => if b = .independent ∨ p = .other then .noSpecialTreatment else .includePeriod
  | .fromPriorHolder b => if b = .independent then .noSpecialTreatment else .includePeriod
  | .repurchase n | .replacement1042 n | .divestiture1043 n =>
    if n = 0 then .noSpecialTreatment else .includePeriod
  | .distributedSharesOrRights b => if b then .includePeriod else .noSpecialTreatment
  | .subscriptionExercised => .fromExercise x.acquired
  | .delivery _ mtm p => if mtm ∨ p ≠ .capital then .noSpecialTreatment else .includePeriod
  | .fromDecedent d b | .transfer1040 d b =>
    if (Procedure.months d 12).stamp < x.sold.stamp ∨ ¬b then .noSpecialTreatment else .deemLong
  | .reinvestment1045 n | .oldZone1397B n =>
    if n = 0 ∨ x.purpose = .activeBusiness1202c2A ∨ x.purpose = .empowerment1202a2 then
      .noSpecialTreatment else .includePeriod
  | .partnershipDistribution => if x.purpose ≠ .inventory735a2 then .apply735b else .noSpecialTreatment

theorem all_events (x : Sale) : Assets.holding (event x) = statutoryTime x := by
  by_cases q : x.purpose = .qualifyFor1045
  · simp [event,statutoryTime,q,Assets.holding]
  · cases hs : x.source <;> simp [event,statutoryTime,hs,q,Assets.holding,Assets.tack] <;> grind

structure Period where
  earliestAcquisition : Date
  countedDays : Nat
  overOneYear : Option Bool
  deemedLong : Bool
  deriving Repr, DecidableEq, ToJson

def dated (x : Sale) :=
  x.sold.valid2025 && x.acquired.valid && civilDay x.acquired ≤ civilDay x.sold &&
  x.source.death.all (fun d => d.valid && civilDay d ≤ civilDay x.acquired)

def available (p : Prior) (x : Sale) :=
  p.acquired.valid && p.transferred.valid &&
  civilDay p.acquired + p.interveningDaysNotHeld ≤ civilDay p.transferred &&
  civilDay p.transferred ≤ civilDay x.acquired

-- A calendar year can cover 365 or 366 days. For separated intervals
-- report the exact counted days even at an unresolved anniversary.
def overYear (a d : Date) (gap counted : Nat) : Option Bool :=
  if gap = 0 then some (d.stamp > (Procedure.months a 12).stamp)
  else if counted = 366 then none
  else some (counted > 366)

def missingDates := "Supply a 2025 disposition and ordered, valid acquisition and death dates."
def missingCharacter := "Identify taxable stock dividends separately from rights or other distributions."
def missingPrior := "Supply a matched nonoverlapping predecessor lot and prior interruptions."

def credited (x : Sale) : Outcome Period :=
  match x.prior with
  | none => .needs missingPrior
  | some p =>
    if !available p x then .needs missingPrior else
      let gap := p.interveningDaysNotHeld + (civilDay x.acquired - civilDay p.transferred)
      let n := civilDay x.sold - civilDay p.acquired - gap
      .special ⟨p.acquired,n,overYear p.acquired x.sold gap n,false⟩

def linked (x : Sale) (y : Outcome Period) : Prop :=
  match x.prior with
  | none => y = .needs missingPrior
  | some p =>
    if available p x then
      let oldDays := civilDay p.transferred - civilDay p.acquired - p.interveningDaysNotHeld
      let n := oldDays + (civilDay x.sold - civilDay x.acquired)
      let gap := civilDay x.acquired - civilDay p.transferred + p.interveningDaysNotHeld
      y = .special ⟨p.acquired,n,overYear p.acquired x.sold gap n,false⟩
    else y = .needs missingPrior

theorem periods_add (x : Sale) (y : Outcome Period) (ordered : dated x) :
    credited x = y ↔ linked x y := by
  cases hz : x.prior with
  | none => simp [credited,linked,hz,eq_comm]
  | some p =>
    by_cases hp : available p x
    · have ord := ordered
      have valid := hp
      simp only [dated,available,Bool.and_eq_true,decide_eq_true_eq] at ord valid
      have gap := CheckFederalRollover.nonholding_days _ _ _ _ _ valid.1.2 valid.2 ord.1.2
      simp only [credited,linked,hz,hp,Bool.not_true,Bool.false_eq_true,ite_false,ite_true,gap]
      rw [Nat.add_comm (civilDay x.acquired - civilDay p.transferred)]
      exact eq_comm
    · simp [credited,linked,hz,hp,eq_comm]

/-- Title by bequest, devise or inheritance relates back to death under
    26 CFR §1.1014-4(a)(2), even upon later delivery by the estate.
    A §1040 transfer retains its own acquisition date. -/
def acquiredForTax (x : Sale) : Date :=
  match x.source with
  | .fromDecedent death true => death
  | _ => x.acquired

def run (x : Sale) : Outcome Period :=
  if !dated x then .needs missingDates else
  let date := acquiredForTax x
  let n := civilDay x.sold - civilDay date
  match Assets.holding (event x) with
  | .deemLong => .special ⟨date,n,some true,true⟩
  | .fromExercise a =>
    .special ⟨a,n+1,some (x.sold.stamp ≥ (ISO.afterMonths a 12).stamp),false⟩
  | .noSpecialTreatment =>
    match x.source with
    | .distributedSharesOrRights false => .needs missingCharacter
    | .taxableStockDividend =>
      .ordinary ⟨date,n+1,some (x.sold.stamp ≥ (ISO.afterMonths date 12).stamp),false⟩
    | _ => .ordinary ⟨date,n,some ((Procedure.months date 12).stamp < x.sold.stamp),false⟩
  | .includePeriod | .apply735b => credited x

def law (x : Sale) (y : Outcome Period) : Prop :=
  if dated x then
    let date := acquiredForTax x
    let elapsed := civilDay x.sold - civilDay date
    match statutoryTime x with
    | .noSpecialTreatment =>
      match x.source with
      | .distributedSharesOrRights false => y = .needs missingCharacter
      | .taxableStockDividend =>
        y = .ordinary ⟨date,1+elapsed,some ((ISO.afterMonths date 12).stamp ≤ x.sold.stamp),false⟩
      | _ => y = .ordinary ⟨date,elapsed,some (x.sold.stamp > (Procedure.months date 12).stamp),false⟩
    | .deemLong => y = .special ⟨date,elapsed,some true,true⟩
    | .fromExercise a =>
      y = .special ⟨a,1+elapsed,some ((ISO.afterMonths a 12).stamp ≤ x.sold.stamp),false⟩
    | .apply735b | .includePeriod => linked x y
  else y = .needs missingDates

theorem agrees (x : Sale) (y : Outcome Period) : run x = y ↔ law x y := by
  by_cases h : dated x
  · simp only [run,law,h,Bool.not_true,Bool.false_eq_true,ite_false,ite_true,all_events]
    cases statutoryTime x with
    | includePeriod | apply735b => exact periods_add x y h
    | deemLong => exact eq_comm
    | fromExercise _ => simp [Nat.add_comm,eq_comm]
    | noSpecialTreatment =>
      simp only
      split <;> simp [Nat.add_comm,eq_comm]
  · simp [run,law,h,eq_comm]

def issue : Sale :=
  ⟨⟨2024,7,1⟩,⟨2025,7,1⟩,.subscriptionExercised,.holdingForDisposition,none⟩

def period := rule law run agrees issue

theorem issue_anniversary :
    calNumber ⟨6⟩ = .special ⟨5,false⟩ ∧
    run issue = .special ⟨⟨2024,7,1⟩,366,some true,false⟩ ∧
    run { issue with source := .purchase } = .ordinary ⟨⟨2024,7,1⟩,365,some false,false⟩ ∧
    run { issue with source := .distributedSharesOrRights true } = .needs missingPrior :=
  by decide +kernel

-- Publication 550, ch. 4, "Stock dividends". The day of distribution
-- counts for a taxable stock dividend. §307 stock carries the old period.
theorem dividend_anniversary :
    run {issue with source := .taxableStockDividend} =
      .ordinary ⟨⟨2024,7,1⟩,366,some true,false⟩ ∧
    run {issue with source := .taxableStockDividend, sold := ⟨2025,6,30⟩} =
      .ordinary ⟨⟨2024,7,1⟩,365,some false,false⟩ ∧
    run {issue with source := .distributedSharesOrRights false} = .needs missingCharacter := by decide +kernel

def legacy : Sale :=
  ⟨⟨2025,4,30⟩,⟨2025,5,1⟩,.fromDecedent ⟨2025,4,30⟩ true,.holdingForDisposition,none⟩

theorem one_day_inherited :
    run legacy = .special ⟨⟨2025,4,30⟩,1,some true,true⟩ ∧
    run {legacy with source := .fromDecedent ⟨2025,4,30⟩ false} =
      .ordinary ⟨⟨2025,4,30⟩,1,some false,false⟩ := by decide +kernel

theorem inherited_period (x : Sale) (death : Date) (ordered : dated x)
    (inheritance : x.source = .fromDecedent death true)
    (disposition : x.purpose = .holdingForDisposition) :
    let days := civilDay x.sold - civilDay death
    run x =
      if x.sold.stamp ≤ (Procedure.months death 12).stamp then
        .special ⟨death,days,some true,true⟩
      else .ordinary ⟨death,days,some true,false⟩ := by
  simp [run, all_events, statutoryTime, ordered, inheritance, disposition, acquiredForTax]
  grind

theorem late_distribution :
    run {legacy with source := .fromDecedent ⟨2024,1,1⟩ true} =
      .ordinary ⟨⟨2024,1,1⟩,486,some true,false⟩ ∧
    run {legacy with source := .fromDecedent ⟨2024,5,1⟩ true} =
      .special ⟨⟨2024,5,1⟩,365,some true,true⟩ ∧
    run {legacy with source := .transfer1040 ⟨2024,1,1⟩ true} =
      .ordinary ⟨⟨2025,4,30⟩,1,some false,false⟩ ∧
    run {legacy with source := .transfer1040 ⟨2024,5,1⟩ true} =
      .special ⟨⟨2025,4,30⟩,1,some true,true⟩ := by decide +kernel

-- Trace only the matched replacement that received a basis reduction.
def traceReplacement (x : CheckFederalRollover.Facts) (lotId : Nat)
    (sold : Date) (price : Nat) (purpose : Purpose) : Option (Outcome Period) := do
  let t ← CheckFederalRollover.replacementLot x lotId sold price
  let history := x.sale.stock
  let old : Prior := ⟨CheckFederalShareHistory.exclusionStart history,x.sale.sold,
    CheckFederalShareHistory.lostDays history⟩
  let credit := t.basis.issueBasisReductionsCents
  return run ⟨CheckFederalShareHistory.issueDay t.stock,sold,.reinvestment1045 credit,purpose,some old⟩

def longAnswer : Outcome Period → Option Bool
  | .ordinary p | .special p => p.overOneYear
  | _ => none

set_option maxRecDepth 100000 in
theorem one_replacement_two_tests :
    (traceReplacement CheckFederalRollover.investor 1 ⟨2025,12,31⟩ 250000000
      .holdingForDisposition).bind longAnswer = some true ∧
    (traceReplacement CheckFederalRollover.investor 1 ⟨2025,12,31⟩ 250000000
      .activeBusiness1202c2A).bind longAnswer = some false ∧
    (traceReplacement CheckFederalRollover.investor 3 ⟨2025,12,31⟩ 9000000
      .holdingForDisposition).isNone := by decide +kernel

end TaxLaw.CheckFederalHistoricalTerm
