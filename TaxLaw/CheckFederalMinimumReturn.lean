import TaxLaw.StatutoryCheck
import TaxLaw.CheckFederalMinimumCredits

namespace TaxLaw.CheckFederalMinimumReturn
open Lean StatutoryCheck

open CheckFederalOrdinary (Owner)
open CheckFederalStandard (Assessment)
open CheckFederalRateBands (Mix)

-- Do not floor the signed §63 amount before applying §§56–58.
-- A special calculation, e.g. §1(g), §641(c) or §443(b), can
-- provide its own unaveraged tax and occupied regular brackets.
inductive Source where
  | reported63 (owner : Owner) (signedDollars : Int)
  | household (x : CheckFederalStandard.Return) (itemizedTaxes56Cents : Nat)
  | statusAndDeductions (h : CheckFederalStatus.Facts) (x : CheckFederalStandard.Return) (itemizedTaxes56Cents : Nat)
  | otherMeasure (owner : Owner) (baseDollars : Int)
      (regularBeforeAveraging : Nat) (occupiedBrackets : Nat × Nat)
  | esbtS (baseDollars : Int) (esbtTax14a : Nat) (occupiedBrackets : Nat × Nat)
  deriving Repr, ToJson, FromJson

structure Basis where
  owner : Owner
  signedBase : Int
  taxableRegular : Nat
  known56 : Int
  esbtS : Bool
  separateWorksheet : Option (Nat × (Nat × Nat))
  deriving Repr, DecidableEq

def direct (o : Owner) (t : Int) : Basis := ⟨o,t,t.toNat,0,false,none⟩
def special (o : Owner) (t : Int) (base : Nat) (used : Nat × Nat) (esbt : Bool) : Basis :=
  ⟨o,t,t.toNat,0,esbt,some (base,used)⟩

def signedDollar (units10000 : Int) :=
  if units10000 < 0 then -((5000-units10000)/10000) else (units10000+5000)/10000

-- §56(b)(1): only the standard amount itself, or the itemized
-- taxes disallowed for AMT. §63(b)(8) disaster losses remain.
def onReturn (r : CheckFederalStandard.Return) (a : Assessment) (taxesCents : Nat) : Option Basis :=
  if !CheckFederalStandard.documented r || r.shortDueToAccountingChange443a1 ||
      (a.deductsItems && taxesCents > a.itemsAuthorizedBeforeElectionCents) then none
  else
    let denied := if a.deductsItems then taxesCents else a.standardCents
    let prior := signedDollar a.signedTaxableHundredths
    let newBase := signedDollar (a.signedTaxableHundredths+a.seniorHundredths+100*denied)
    some {direct (.individual r.persons.filing false) prior with known56 := newBase-prior}

def basis : Source → Option Basis
  | .reported63 (.individual _ true) _ => none
  | .reported63 o t => some (direct o t)
  | .household r n => onReturn r (CheckFederalStandard.assess r) n
  | .statusAndDeductions h r n =>
    if CheckFederalStatus.valid h then
      let q := CheckFederalPersonalRates.attach h (CheckFederalStatus.choose h) r
      onReturn q (CheckFederalStandard.assess q) n
    else none
  | .otherMeasure o t base used => some (special o t base used false)
  | .esbtS t tax used => some (special .trust t tax used true)

noncomputable def fromLaw : Source → Option Basis
  | .reported63 (.individual _ true) _ => none
  | .reported63 o t => some (direct o t)
  | .household r n => onReturn r (CheckFederalStandard.assessmentDue r) n
  | .statusAndDeductions h r n =>
    if CheckFederalStatus.valid h then
      let q := CheckFederalPersonalRates.attach h (CheckFederalStatus.classified h) r
      onReturn q (CheckFederalStandard.assessmentDue q) n
    else none
  | .otherMeasure o t tax used => some (special o t tax used false)
  | .esbtS t tax used => some (special .trust t tax used true)

theorem deduction_and_status (s : Source) : basis s = fromLaw s := by
  cases s with
  | reported63 o t =>
    cases o with
    | individual f short => cases short <;> rfl
    | _ => rfl
  | _ => simp [basis,fromLaw,CheckFederalStandard.gross_and_adjusted,CheckFederalStatus.filing_categories]

-- One row per tranche. Include only shares first taxed for AMT in
-- this taxable year, after the dates and amount rules in §§56(b)(3),
-- 83 and 421–424. Same-year dispositions use the regular treatment.
structure Exercise where
  transferredShares : Nat
  soldSameYear : Nat
  firstTaxableValueCents : Nat
  acquisitionCostPerShareCents : Nat
  deriving Repr, ToJson, FromJson

def spread (q : Exercise) :=
  (q.transferredShares-q.soldSameYear)*(q.firstTaxableValueCents-q.acquisitionCostPerShareCents)

def heldAmount (q : Exercise) :=
  let count := q.transferredShares-q.soldSameYear
  q.firstTaxableValueCents*count - q.acquisitionCostPerShareCents*count

theorem held_only (q : Exercise) : spread q = heldAmount q := by
  simp [spread,heldAmount,Nat.mul_sub,Nat.mul_comm]

structure Stack where
  line45And50 : Nat
  regularUnavailable : Nat
  alternativeUnavailable : Nat
  deriving Repr, ToJson, FromJson

structure Details where
  otherSection56 : List Int := []
  section58 : List Int := []
  otherPreferences57 : List Nat := []
  optionExercises : List Exercise := []
  remicFloorDollars : Option Nat := none
  foreign2555 : Option Stack := none
  alternativeGains : Option Mix := none
  regular : CheckFederalMinimumCredits.Regular := {}
  foreign : CheckFederalMinimumCredits.Foreign := .noCredit
  months443d : Option Nat := none
  deriving Repr, ToJson, FromJson

structure Facts where
  source : Source
  regularGains : Mix
  details : Details
  deriving Repr, ToJson, FromJson

def prior (x : Basis) (a : Details) : Int :=
  x.signedBase + x.known56 + a.otherSection56.sum + a.section58.sum + a.otherPreferences57.sum +
    (((a.optionExercises.map spread).sum+50)/100 : Nat)

def calculated (x : Basis) (a : Details) : Int :=
  let options := ((a.optionExercises.map heldAmount).sum+50)/100
  (a.otherPreferences57.sum : Int) + a.section58.sum +
    (a.otherSection56.sum+x.known56+options) + x.signedBase

theorem before_exemption (x : Basis) (a : Details) : prior x a = calculated x a := by
  have h : spread = heldAmount := funext held_only
  simp only [prior,calculated,h]
  omega

def months (a : Details) := a.months443d.getD 12
def valid (x : Basis) (a : Details) :=
  months a > 0 && months a ≤ 12 && a.optionExercises.all (fun i => i.soldSameYear ≤ i.transferredShares) &&
    match x.owner with
    | .individual _ change => !change || a.months443d.isSome
    | _ => a.foreign2555.isNone

-- Annualize the unphased amount. Bracket occupancy, the alternative
-- gain mix, REMIC and foreign worksheets must use the corresponding
-- tax periods. §443(d) prorates tentative tax, not the exemption.
def annual (raw : Int) (count : Nat) :=
  if raw < 0 then -((12*(-raw)+(count/2:Nat))/count) else (12*raw+(count/2:Nat))/count

theorem full_year (t : Int) : annual t 12 = t := by unfold annual; split <;> omega

def regularStack (q : Details) :=
  (q.foreign2555.map (fun s => s.line45And50-s.regularUnavailable)).getD 0

def minimumStack (q : Details) :=
  (q.foreign2555.map (fun s => s.line45And50-s.alternativeUnavailable)).getD 0

def beforeAveraging (x : Basis) (d : Details) (m : Mix) : Nat × (Nat × Nat) :=
  match x.separateWorksheet with
  | some p => p
  | none =>
    let t := x.taxableRegular
    let a := regularStack d
    let gains := if a == 0 then m else CheckFederalPersonalRates.stacked t m
    let base := CheckFederalPersonalRates.assess ⟨x.owner,t⟩ m (if t == 0 then 0 else a)
    (base.regularFormDollars,CheckFederalMinimumRates.occupied x.owner (t+a) gains)

def ordinaryAndOccupied (x : Basis) (d : Details) (m : Mix) : Nat × (Nat × Nat) :=
  let t := x.taxableRegular
  let a := regularStack d
  let gains := if a = 0 then m else CheckFederalPersonalRates.preserve t m
  let tax := CheckFederalPersonalRates.amount ⟨x.owner,t⟩ m (if t = 0 then 0 else a)
  x.separateWorksheet.getD
    (tax.regularFormDollars,CheckFederalMinimumRates.regularBands x.owner (a+t) gains)

theorem ordinary_comparison (x : Basis) (d : Details) (m : Mix) :
    beforeAveraging x d m = ordinaryAndOccupied x d m := by
  cases h : x.separateWorksheet <;> simp [beforeAveraging,ordinaryAndOccupied,h,
    CheckFederalMinimumRates.use_regular_brackets,CheckFederalPersonalRates.ordinary_and_foreign,
    CheckFederalPersonalRates.excess_first,Nat.add_comm]

theorem acquisition_and_same_year :
    spread ⟨300,200,12100,2100⟩ = 1000000 ∧ spread ⟨300,300,12100,2100⟩ = 0 ∧
    annual (-18000) 9 = -24000 := by decide +kernel

end TaxLaw.CheckFederalMinimumReturn
