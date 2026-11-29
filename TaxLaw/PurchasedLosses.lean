import TaxLaw.InsurerTransfer

namespace TaxLaw.Reorg
open Lean SourceReading

inductive Succession where
  | corporateLiquidation332 | transfer361 (kind : Kind) (allAssets distributed : Bool)

def succeeds : Succession → Bool
  | .corporateLiquidation332 => true
  | .transfer361 k a d => k != .stockB && k != .recapE && shareholderRoute k a d

def formOnly : Succession → Bool
  | .transfer361 .changeF _ _ => true
  | _ => false

structure InheritedYear where
  event : Succession
  /-- First year ending AFTER the transfer. -/
  daysAfter : Nat
  daysTotal : Nat
  taxableBeforeNOL : Nat
  netGainBeforeCapitalLoss : Nat
  us38or53Items : List Nat
  correspondingLocalItems : List Nat

def takeOver (localLaw : Bool) := direct (fun x : InheritedYear =>
    succeeds x.event && x.daysTotal > 0 && x.daysAfter ≤ x.daysTotal)
  (fun x =>
    let normal := !formOnly x.event
    let days := if normal then x.daysAfter else x.daysTotal
    (normal,normal,DRD.ratio days x.daysTotal x.taxableBeforeNOL,
     DRD.ratio days x.daysTotal x.netGainBeforeCapitalLoss,
     if localLaw then x.correspondingLocalItems else x.us38or53Items))

def attributes : Article "US:381" := ⟨takeOver false⟩
def localCredits : Article "CA:24471" := ⟨takeOver true⟩

/-- Adjusted federal long-term rate, hundredths of one percent,
    Nov 2024 through Dec 2025. IRS monthly revenue rulings table 3. -/
def adjusted := [314,343,343,367,364,349,350,361,371,364,365,358,350,345]
def exemptRate (month : Nat) :=
  ((adjusted.drop (month-1)).take 3).foldl max 0

theorem monthly_rulings :
    ((List.range 12).map (fun n => exemptRate (n+1))) =
    [343,367,367,367,364,361,371,371,371,365,365,358] := by decide +kernel

structure Shift where
  holder : Nat
  /-- Value percentages in millionths, AFTER the 5% rules,
      separate public groups and attribution. -/
  lowInTestPeriod : Nat
  onTest : Nat
  deriving Repr, FromJson, ToJson

def increases (holders : List Shift) := (holders.map (fun h => h.onTest-h.lowInTestPeriod)).sum
def change (holders : List Shift) := decide (increases holders > 500000)

def builtIn (assets : Nat) (net : Int) :=
  if net.natAbs > 10000000 || 20*net.natAbs > 3*assets then net else 0

structure LimitYear where
  lossCorporationAndShift : Bool
  holders : List Shift
  adjustedEquityValue : Nat
  rateBP : Nat
  uncoveredBeforeOrOnChange : Nat
  daysAfter : Nat
  yearDays : Nat
  unusedOrdinary : Nat
  unusedSpecial : Nat
  eligibleRBIG338AndOtherMinimumIncreases : Nat
  failedTwoYearContinuation : Bool
  courtReliefApplies : Bool
  secondChangeSpecialZero : Bool
  federalRestructuring382n : Bool
  /-- Only federal disallowed interest would make this a
      loss corporation under §382(k)(1). -/
  only163jInterest : Bool

def limited (ca : Bool) (x : LimitYear) :=
  x.lossCorporationAndShift && change x.holders &&
    !(ca && x.only163jInterest) && !x.courtReliefApplies && !(!ca && x.federalRestructuring382n)

def allowance (x : LimitYear) :=
  let regular := DRD.ratio (x.rateBP*x.daysAfter) (10000*x.yearDays) x.adjustedEquityValue
  let special := x.eligibleRBIG338AndOtherMinimumIncreases+x.unusedSpecial
  if x.secondChangeSpecialZero then 0 else
    (if x.failedTwoYearContinuation then 0 else regular+x.unusedOrdinary) + special

def ownershipRule (ca : Bool) := direct (limited ca)
  (fun t => (allowance t,t.uncoveredBeforeOrOnChange,!ca))

def limits : Article "US:382" := ⟨ownershipRule false⟩
def adjustmentsUS : Article "CA:24459" := ⟨ownershipRule true⟩
def adjustmentIndividual : Article "CA:17323" := ⟨ownershipRule true⟩
def vintage : Article "CA:24472" := ⟨direct (fun _ => true)
  (fun d : Nat × Nat => d.1 ≥ 19960101 && d.2 ≥ 19960101)⟩
def banks : Article "CA:24458" :=
  ⟨direct (fun changeDate : Nat => changeDate > 0) (fun _ => "notice200883NotApplicable")⟩

theorem special_only (x : LimitYear) (fail : x.failedTwoYearContinuation)
    (ok : x.secondChangeSpecialZero = false) :
    allowance x = x.eligibleRBIG338AndOtherMinimumIncreases+x.unusedSpecial := by
  simp [allowance,fail,ok]

theorem state_tarp (x : LimitYear) :
    limited true {x with federalRestructuring382n := true} = limited true x := by
  simp [limited]

structure Pool where
  originalLimit : Nat
  prechangeCapitalUsed : Nat
  prechangeLossInterestUsed : Nat
  /-- Tax attributable to remaining amount, after §383 ordering
      including excess foreign taxes, as separately computed. -/
  remainingTaxCapacity : Nat
  federalExcess : Nat
  localExcess : Nat

def credits (state : Bool) := direct (fun p : Pool =>
    p.prechangeCapitalUsed+p.prechangeLossInterestUsed ≤ p.originalLimit)
  (fun p => (p.originalLimit-p.prechangeCapitalUsed-p.prechangeLossInterestUsed,
             min p.remainingTaxCapacity (if state then p.localExcess else p.federalExcess)))

def excessCredits : Article "US:383" := ⟨credits false⟩
def otherCredits : Article "CA:24481" := ⟨credits true⟩

structure Acquisition where
  acquiredControl1504orReorgACD : Bool
  gainIssuerItself : Bool
  fiveYearSameGroupAsModified : Bool
  recognizedInPeriod : Nat
  remainingNetBuiltInGain : Nat
  totalIncome : Nat

def separateGains (t : Acquisition) :=
  if t.acquiredControl1504orReorgACD && !t.gainIssuerItself && !t.fiveYearSameGroupAsModified
    then t.totalIncome-min t.recognizedInPeriod t.remainingNetBuiltInGain else t.totalIncome

def preAcquisition : Article "US:384" := ⟨direct (fun _ => true) separateGains⟩

theorem own_losses (x : Acquisition) (same : x.gainIssuerItself) :
    separateGains x = x.totalIncome := by simp [separateGains,same]

end TaxLaw.Reorg
