import TaxLaw.AllocatedCredits

namespace TaxLaw.Incentives
open SourceReading Lean

structure Assets where
  rehabilitation : Nat
  energy : Nat
  coal : Nat
  gasification : Nat
  advancedEnergy : Nat
  advancedManufacture : Nat
  cleanElectric : Nat

def investmentTotal (a : Assets) :=
  a.rehabilitation + a.energy + a.coal + a.gasification +
    a.advancedEnergy + a.advancedManufacture + a.cleanElectric
def investments : Article "US:46" := ⟨direct (fun _ => true) investmentTotal⟩

inductive EndUse where
  | deathTransfer | section381 | mereForm (retainedUse substantialInterest : Bool)
  | other

def preserved : EndUse → Bool
  | .deathTransfer | .section381 => true
  | .mereForm r s => r && s
  | .other => false

structure Cessation where
  event : EndUse
  fullYears : Nat
  lostAllowedBeforePercent : Nat
  section39Adjustment : Nat
  energyOrCleanElectricOnly : Bool
  ordinaryDispositionOnly : Bool

def rateRemaining (years : Nat) := 5 - years
def basisPart (energy : Bool) (n : Nat) := if energy then DRD.ratio 1 2 n else n
def ordinaryRecapture (x : Cessation) :=
  let paid := DRD.ratio (rateRemaining x.fullYears) 5 x.lostAllowedBeforePercent
  let restored := basisPart x.energyOrCleanElectricOnly (paid+x.section39Adjustment)
  (paid,x.section39Adjustment,restored)

def noRecapture (q : Cessation) := q.fullYears ≥ 5 || preserved q.event
def endedUse : Article "US:50" :=
  ⟨checked Cessation.ordinaryDispositionOnly noRecapture ordinaryRecapture (fun _ => (0,0,0))
    (fun q => if noRecapture q then (0,0,0) else ordinaryRecapture q) (fun _ _ => rfl)⟩

theorem phase_out (k : Nat) : rateRemaining (k+1) ≤ rateRemaining k ∧
    (rateRemaining k = 0 ↔ k ≥ 5) := by
  unfold rateRemaining; omega

structure Preservation where
  placed : Nat
  priorUseCertifiedDepreciableFederalNoSpecialCase : Bool
  measuringAdjustedBasis : Nat
  inSelectedWindow : Nat
  months : Nat
  phasedPreStartPlan : Bool
  includedQualifiedExpense : Nat
  californiaApprovedTimelyQualifiedAndAuthorized : Bool
  caCost : Nat
  allocated : Nat
  surplusAffordableTractBaseOrTransit : Bool
  housingUnits : Nat
  residenceOnly : Bool
  ownerOccupiedWithinTwoYears : Bool
  yearsSinceLastResidentialCredit : Option Nat
  modified86 : Nat
  deriving Repr, ToJson, FromJson

abbrev substantial (basis expenses : Nat) := max 5000 basis < expenses
def federalHistoric (p : Preservation) :=
  !p.residenceOnly && p.priorUseCertifiedDepreciableFederalNoSpecialCase &&
    (p.months == 24 || (p.phasedPreStartPlan && p.months == 60)) &&
    decide (substantial p.measuringAdjustedBasis p.inSelectedWindow)

def federalRestoration (q : Preservation) :=
  let share := DRD.ratio 1 25 q.includedQualifiedExpense
  (DRD.ratio 1 5 q.includedQualifiedExpense,share,q.placed+4)

def nationalRegister : Article "US:47" := ⟨direct federalHistoric federalRestoration⟩

def stateApproved (future corp : Bool) (x : Preservation) :=
  (if future then 2027 ≤ x.placed && x.placed < 2032 else 2021 ≤ x.placed && x.placed < 2027) &&
    x.californiaApprovedTimelyQualifiedAndAuthorized && 0 < x.allocated &&
    (!x.residenceOnly || (!corp && !future && x.ownerOccupiedWithinTwoYears &&
      x.modified86 ≤ 200000 && !x.yearsSinceLastResidentialCredit.any (fun t => t < 10)))

def rehabCost (future : Bool) (x : Preservation) :=
  let divisor := if !future && x.surplusAffordableTractBaseOrTransit then 4 else 5
  let n := min x.allocated (DRD.ratio 1 divisor x.caCost)
  if future then min 5000000 n
  else if x.residenceOnly then
    if x.caCost < divisor*5000 || n < 5000 then 0 else min n 25000
  else n

structure Rehabilitation where
  federalBasisReduction : Nat
  federalAnnual : Nat
  stateFirst : Allowed
  stateBasisReduction : Nat
  stateReviewScore : Option Nat
  deriving DecidableEq, Repr, ToJson

def restore (future corp : Bool) (p : Preservation) :=
  let n := if stateApproved future corp p then rehabCost future p else 0
  let score := if future && stateApproved true corp p then some (p.caCost+600000*p.housingUnits) else none
  let f := if federalHistoric p then federalRestoration p else (0,0,0)
  Rehabilitation.mk f.1 f.2.1 (grant n (some 8) (if n == 0 then 0 else p.caCost)) n score

def caRestoration (future corp : Bool) :=
  direct (stateApproved future corp) (restore future corp)
def pastHome : Article "CA:17053.91" := ⟨caRestoration false false⟩
def nextHome : Article "CA:17053.92" := ⟨caRestoration true false⟩
def pastFirm : Article "CA:23691" := ⟨caRestoration false true⟩
def nextFirm : Article "CA:23692" := ⟨caRestoration true true⟩

theorem versions_disjoint (corp : Bool) (p : Preservation) :
    stateApproved true corp p → ¬stateApproved false corp p := by
  unfold stateApproved; simp; omega

/-- Ordinary owner without leases, dispositions, grants, partners
    or other projects. Basis is reduced once at service. -/
def restored (q : Preservation) : Except String Rehabilitation := do
  if q.placed != 2025 || (q.residenceOnly && q.caCost ≤ 25000) then
    throw "Require 2025 eligible projects. For residential expenses through $25,000 review OHP allocation thresholds"
  return restore false false q

def works (enhanced home : Bool) (magi := 200000) : Preservation :=
  ⟨2025,!home,100000,140000,24,false,140000,true,140000,40000,enhanced,
    1,home,true,none,magi⟩

theorem personal_ceiling (x : Preservation) (h : x.residenceOnly) :
    (restore false false x).stateBasisReduction ≤ 25000 := by
  simp only [restore,rehabCost,h,Bool.false_eq_true,↓reduceIte]
  repeat' split
  all_goals omega

end TaxLaw.Incentives
