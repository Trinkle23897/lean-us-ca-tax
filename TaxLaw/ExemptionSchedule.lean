import TaxLaw.CareDocuments
namespace TaxLaw.JointCondition
open Lean
open TaxCode.Individual California PersonalCredit
-- A positive index ratio in basis points for the June-to-June
-- all-items CA CPI, whose notice is due by August 1.
def transmissionDue (year : Nat) := if 1989 ≤ year then some (year*10000+801) else none
def nearest (factor prior : Nat) := (prior*factor+5000)/10000
def previous : Filing → Nat
  | .mfj | .qss => 489719
  | .single | .mfs => 244857
  | .hoh => 367291
-- §17054.1(c)(2) still cites §17054.6. This number has no
-- corresponding text in the CA snapshot. Do not invent its base.
inductive ExemptionSource where
  | ordinary | other17054_6 | elsewhere
def phaseHere (year : Nat) (base : ExemptionSource) : Option Bool :=
  if year < 1991 then some false else
  match base with
  | .ordinary => some true
  | .other17054_6 => none
  | .elsewhere => some false
def baseThreshold : Filing → Nat
  | .qss | .mfj => 200000
  | .hoh => 150000
  | _ => 100000
def effectiveThreshold (year : Nat) (status17021_5 : Filing) (confirmedAnnual : Option Nat) :=
  if year < 1991 then none
  else if year == 1991 then some (baseThreshold status17021_5) else confirmedAnnual
theorem original_thresholds (y : Nat) (s : Filing) (year : 1992 ≤ y) :
    phaseHere y .ordinary = some true ∧ phaseHere y .other17054_6 = none ∧
    effectiveThreshold 1991 s none = some (baseThreshold s) ∧
    effectiveThreshold y s none = none := by
  simp [phaseHere,effectiveThreshold]; grind

def dependenceAmount (year factor priorUnreduced person : Nat) (notice99040 : Bool) :=
  if year ≥ 2009 && year < (if notice99040 then 2013 else 2011) then person
  else if year == 1999 then 227 else nearest factor priorUnreduced
theorem indexed_credits (f : Filing) (notice : Bool) :
    transmissionDue 2025 = some 20250801 ∧
    nearest 10300 149 = 153 ∧ 2*nearest 10300 149 = 306 ∧ nearest 10300 298 ≠ 306 ∧
    dependenceAmount 2025 10300 461 153 notice = 475 ∧
    (nearest 10300 (previous f) : Int) = California.threshold f := by
  cases f <;> cases notice <;> decide +kernel

theorem suspension_ends (year factor raw adjusted : Nat) (notice : Bool)
    (past : (if notice then 2013 else 2011) ≤ year) :
    dependenceAmount year factor raw adjusted notice = nearest factor raw := by
  cases notice <;> simp [dependenceAmount] at * <;> grind

-- Measurements in the better eye with correction. The angle is
-- measured at the widest diameter, in thousandths of a degree.
def sightLimit (n d angle : Nat) :=
  d ≠ 0 && (10*n ≤ d || angle ≤ 20000)
theorem sight_or_field (n d angle : Nat) (ok : d > 0) :
    sightLimit n d angle ↔ 200*n ≤ 20*d ∨ (200*n > 20*d ∧ angle ≤ 20000) := by
  simp [sightLimit]; omega

def separateBlind (f : Filing) (amt : Nat) (blind claimed : Bool) :=
  f == .mfs && amt == 0 && blind && !claimed
theorem personal_units (p : Person) (f : Filing) (amt : Nat) (c : Bool) :
    personUnits p true = 0 ∧
    (personUnits p false = 3 ↔ p.age ≥ 65 ∧ p.blind) ∧
    (separateBlind f amt p.blind c ↔ f = .mfs ∧ amt = 0 ∧ p.blind ∧ c = false) := by
  simp [personUnits,separateBlind]; grind

def basicPair (mixed : Bool) (u : Nat) := if mixed then (u,u) else (u+u,0)
def rateStep (f : Filing) : Int := if f == .mfs then 1250 else 2500
theorem bracket_of_reduction (f : Filing) (a k : Int)
    (h : 0 < k) (above : (k-1)*rateStep f < a-California.threshold f)
    (below : a-California.threshold f ≤ k*rateStep f) :
    creditLoss f a = 6*k := by
  cases f <;> simp [creditLoss,rateStep,California.pos] at * <;> omega

theorem joint_reduction (loss : Int) (mixed : Bool) :
    let q := basicPair mixed (153-loss).toNat
    (q.1+q.2 : Int) = pos (306-2*loss) ∧ (mixed → q.1 = q.2) := by
  cases mixed <;> simp [basicPair,pos] <;> omega

-- The §17560 increases remain outside the allowed personal credit.
def exemptionLimit (ordinary excessD excessE requested : Nat) :=
  min requested (ordinary-excessD-excessE)
theorem excess_outside (d e amount t : Nat) (total : d+e ≤ t) :
    d+e ≤ t-exemptionLimit t d e amount := by
  unfold exemptionLimit; omega

theorem reduction_precedes_share (h : Household) (st : California.Facts) (a ss : Int) (el : Option Bool) :
    let s := individual h st a ss el
    s.exemptionCredit =
      min s.source.regular (portion (exemption h st.spouseDependent a) s.source.exemptionShare) :=
  rfl
end TaxLaw.JointCondition
