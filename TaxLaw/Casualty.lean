import California.Year

/-! IRC §§63(b)(8), 165(h),(i). 2025 rules including PL 119-108
    §2(d). California §§17204,17207.14. Whole-dollar amounts.
    Several assets may be lost in ONE casualty. Aggregate first.
    Federal and California previous-year elections are not pooled. -/
namespace TaxLaw.Casualty
open California Lean

structure UnitLoss where
  adjustedFedBasis : Nat
  adjustedCABasis : Nat
  declineInFairMarketValue : Nat
  paidOrExpectedCompensation : Nat
  coveredPortionLostThroughUntimelyClaim : Nat
  estateTaxLossClaimed : Bool
  deriving Repr, FromJson, ToJson

def measured (state : Bool) (p : UnitLoss) :=
  if p.estateTaxLossClaimed then 0 else
    (min (if state then p.adjustedCABasis else p.adjustedFedBasis) p.declineInFairMarketValue) -
      p.paidOrExpectedCompensation - p.coveredPortionLostThroughUntimelyClaim

theorem loss_capped (state : Bool) (p : UnitLoss) :
    measured state p ≤ p.declineInFairMarketValue ∧
    measured state p ≤ (if state then p.adjustedCABasis else p.adjustedFedBasis) ∧
    (p.estateTaxLossClaimed → measured state p = 0) := by
  unfold measured; split <;> grind

inductive FederalFinding where
  | notFederal | otherStafford | stafford401MajorInArea (femaStart : Date)
  deriving Repr, DecidableEq, ToJson, FromJson

structure Loss where
  identifier : Nat
  day : Date
  federalAttribution : FederalFinding
  inPresidentDesignatedArea : Bool
  governorEmergencyInCA : Bool
  electPriorFederal : Bool
  electPriorCA : Bool
  assets : List UnitLoss
  deriving Repr, FromJson, ToJson

def qualified (x : Loss) : Bool :=
  match x.federalAttribution with
  | .stafford401MajorInArea start => x.inPresidentDesignatedArea &&
      20191228 ≤ start.stamp && start.stamp < 20270101 && start.stamp ≤ x.day.stamp
  | _ => false

def previous (state : Bool) (x : Loss) :=
  if state then x.electPriorCA else x.electPriorFederal

def allowElection (state : Bool) (x : Loss) :=
  (x.federalAttribution != .notFederal && x.inPresidentDesignatedArea) ||
  (state && x.governorEmergencyInCA && 2014 ≤ x.day.year && x.day.year < 2029)

def amount (state : Bool) (x : Loss) := (x.assets.map (measured state)).sum

def afterPerEvent (state : Bool) (x : Loss) :=
  amount state x - if !state && qualified x then 500 else 100

theorem declared_window (x : Loss) (s : Date) (major : x.federalAttribution = .stafford401MajorInArea s) :
    qualified x = true ↔ x.inPresidentDesignatedArea ∧ 20191228 ≤ s.stamp ∧ s.stamp < 20270101 ∧
      s.stamp ≤ x.day.stamp := by simp [qualified,major,and_assoc]

structure Totals where
  precedingRawLoss : Nat := 0
  offsetsOnly : Nat := 0
  ordinaryLoss : Nat := 0
  specialLoss : Nat := 0
  deriving Repr, DecidableEq, ToJson

def accumulate (state : Bool) (t : Totals) (p : Loss) : Totals :=
  if previous state p then {t with precedingRawLoss := t.precedingRawLoss + amount state p}
  else if state then {t with ordinaryLoss := t.ordinaryLoss + afterPerEvent true p}
  else if qualified p then {t with specialLoss := t.specialLoss + afterPerEvent false p}
  else if p.federalAttribution == .notFederal then
    {t with offsetsOnly := t.offsetsOnly + afterPerEvent false p}
  else {t with ordinaryLoss := t.ordinaryLoss + afterPerEvent false p}

theorem one_year_only (state : Bool) (t : Totals) (p : Loss) (prior : previous state p) :
    (accumulate state t p).offsetsOnly = t.offsetsOnly ∧
    (accumulate state t p).ordinaryLoss = t.ordinaryLoss ∧
    (accumulate state t p).specialLoss = t.specialLoss := by simp [accumulate,prior]

structure Allowed where
  totals : Totals
  taxableAsCapital : Bool
  excessGain : Nat
  lossesAgainstGains : Nat
  usableEitherElection : Nat
  additionalIfItemizing : Nat
  deriving Repr, DecidableEq, ToJson

def allowance (t : Totals) (gains agi : Nat) : Allowed :=
  let losses := t.offsetsOnly + t.ordinaryLoss + t.specialLoss
  let afterBlocked := gains-t.offsetsOnly
  let special := t.specialLoss-afterBlocked
  let excess := t.specialLoss+t.ordinaryLoss-afterBlocked
  ⟨t,gains>losses,gains-losses,min gains losses,special,excess-special-((agi+5)/10)⟩

theorem gain_first (x : Totals) (g a : Nat) :
    let t := allowance x g a
    t.excessGain+t.lossesAgainstGains = g ∧
    t.lossesAgainstGains+t.usableEitherElection+t.additionalIfItemizing ≤
      x.offsetsOnly+x.ordinaryLoss+x.specialLoss ∧
    (t.excessGain > 0 → t.taxableAsCapital ∧ t.usableEitherElection=0 ∧ t.additionalIfItemizing=0) := by
  simp only [allowance,decide_eq_true_eq]; omega

theorem not_floored (x : Totals) (g a b : Nat) :
    (allowance x g a).usableEitherElection = (allowance x g b).usableEitherElection := rfl

structure Facts where
  unresolvedValuationInsuranceOrElections : Bool
  priorYearOrDifferentYearLossDiscoveredNow : Bool
  recognizedCasualtyGains : Nat
  cases : List Loss
  deriving Repr, FromJson, ToJson

structure Both where
  federal : Allowed
  california : Allowed
  deriving DecidableEq, Repr, ToJson

def sum (x : Facts) (agi : Nat) (state : Bool) :=
  allowance (x.cases.foldl (accumulate state) {}) x.recognizedCasualtyGains agi

def conflicting (x : Loss) : Bool :=
  match x.federalAttribution with
  | .notFederal => x.inPresidentDesignatedArea
  | .otherStafford => false
  | .stafford401MajorInArea start =>
    !x.inPresidentDesignatedArea || !start.valid || start.stamp > x.day.stamp

-- Gains affect AGI and Schedule D, including the character of each
-- constituent gain/loss. Do not silently skip those interactions.
def check (x : Facts) (positiveAGI : Nat) : Except String Both := do
  if x.unresolvedValuationInsuranceOrElections || x.priorYearOrDifferentYearLossDiscoveredNow ||
      x.recognizedCasualtyGains != 0 || (x.cases.map Loss.identifier).eraseDups.length != x.cases.length then
    throw "Require resolved same-year personal losses, no casualty gains, one group per distinct event"
  for p in x.cases do
    if !p.day.valid2025 || conflicting p || p.assets.isEmpty ||
        (p.electPriorFederal && !allowElection false p) || (p.electPriorCA && !allowElection true p) ||
        p.assets.any (fun k => k.paidOrExpectedCompensation > min k.adjustedFedBasis k.adjustedCABasis) then
      throw "Review casualty date, grouping, insurance gain, area, declaration and preceding-year elections"
  return ⟨sum x positiveAGI false,sum x positiveAGI true⟩

def sample (major priorCA : Bool) : Facts :=
  let date : Date := ⟨2025,1,7⟩
  let federal := if major then FederalFinding.stafford401MajorInArea date else .notFederal
  ⟨false,false,0,[⟨1,date,federal,major,true,false,priorCA,
    [⟨80000,80000,42000,15000,0,false⟩,⟨3000,3000,8000,0,0,false⟩]⟩]⟩

theorem single_casualty :
    let v := sample true false
    (sum v 100000 false).usableEitherElection = 29500 ∧
    (sum v 100000 true).additionalIfItemizing = 19900 ∧
    (sum (sample false false) 100000 false).usableEitherElection = 0 ∧
    (sum (sample true true) 100000 true).totals.precedingRawLoss = 30000 := by decide +kernel

end TaxLaw.Casualty
