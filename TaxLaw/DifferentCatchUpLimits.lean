import TaxLaw.SmallerPlans
namespace TaxLaw.RetirementLaw
open Lean
/-- Six forms of plan in §414(v)(6)(A). An age-based elective
    deferral to a SEP requires an arrangement permitting it.
    Participant and employer-group eligibility are tested before
    looking up the indexed limits. -/
inductive ArrangementV where
  | employeesTrust | annuity403b | government457 | sep | simple401k | simpleIRA | ineligible
  deriving Repr, DecidableEq, ToJson, FromJson

def usesSimple (k : ArrangementV) := k == .simple401k || k == .simpleIRA

def combinedV (z : Bool × ArrangementV × ArrangementV) :=
  z.1 && z.2.1 != .ineligible && z.2.2 != .ineligible &&
    ((z.2.1 == .government457) == (z.2.2 == .government457))

theorem government_separate_group (z : Bool × ArrangementV × ArrangementV) (v : Bool) :
    some (combinedV z) = some v ↔
    (v ↔ z.1 ∧ z.2.1 ≠ .ineligible ∧ z.2.2 ≠ .ineligible ∧
     (z.2.1 = .government457 ↔ z.2.2 = .government457)) := by
  obtain ⟨s,a,b⟩ := z; cases v <;> simp [combinedV] <;> grind

structure AtLimit where
  ageByEnd : Nat
  plan : ArrangementV
  simple : SimpleRule
  catchUpPermitted : Bool
  planOffersHigher60 : Bool
  noOtherDeferralPossibleUnderLimit : Bool
  compensation415c3 : Nat
  otherElectiveDeferrals : Nat
  higher457b3AppliesThisYear : Bool
  deriving Repr, ToJson, FromJson

def applicableAge (q : AtLimit) :=
  q.ageByEnd ≥ 50 && q.plan != .ineligible && q.catchUpPermitted &&
    q.noOtherDeferralPossibleUnderLimit && !q.higher457b3AppliesThisYear

def enhanced (q : AtLimit) := q.planOffersHigher60 && 60 ≤ q.ageByEnd && q.ageByEnd < 64

/-- IRS Notice 2024-80 and 26 CFR 1.414(v)-1. An individual permitted
    the 60–63 limit does not further increase it by 10 percent. -/
def ceiling25 (q : AtLimit) :=
  if usesSimple q.plan then
    if enhanced q then 5250 else if q.simple == .standard then 3500 else 3850
  else if enhanced q then 11250 else 7500

def extra25 (q : AtLimit) :=
  if applicableAge q then min (ceiling25 q) (q.compensation415c3-q.otherElectiveDeferrals) else 0

def CanCatchUp (q : AtLimit) :=
  q.plan ≠ .ineligible ∧ q.catchUpPermitted ∧ q.noOtherDeferralPossibleUnderLimit ∧
  ¬q.higher457b3AppliesThisYear ∧ 50 ≤ q.ageByEnd

def PublishedExtra (q : AtLimit) (n : Nat) :=
  let senior := q.planOffersHigher60 ∧ 60 ≤ q.ageByEnd ∧ q.ageByEnd ≤ 63
  if q.plan ∈ [ArrangementV.simple401k,.simpleIRA] then
     ((senior ∧ n = max 5000 (3500*3/2)) ∨
      (¬senior ∧ n = if q.simple = .standard then 3500 else 110*3500/100))
  else ((senior ∧ n = max 10000 (7500*3/2)) ∨ (¬senior ∧ n = 7500))

theorem no_stacked_increase (q : AtLimit) (n : Nat) :
    ceiling25 q = n ↔ PublishedExtra q n := by
  simp [ceiling25,PublishedExtra,usesSimple,enhanced]
  grind

def LimitedCatchUp (q : AtLimit) (n : Nat) :=
  (CanCatchUp q ∧ ∃ v, PublishedExtra q v ∧
     n = min v (q.compensation415c3-q.otherElectiveDeferrals)) ∨
  (¬CanCatchUp q ∧ n = 0)

theorem within_remaining_compensation (q : AtLimit) (n : Nat) :
    some (extra25 q) = some n ↔ LimitedCatchUp q n := by
  simp [extra25,LimitedCatchUp,←no_stacked_increase,applicableAge,CanCatchUp]
  grind

def simpleDollar (r : SimpleRule) := if r == .standard then 16500 else 17600

def simpleDollars (q : SimpleEmployer × AtLimit) : Option (Nat × Nat) := do
  if !usesSimple q.2.plan then none else
  let r ← simpleRule q.1
  some (simpleDollar r,extra25 {q.2 with simple := r})

theorem recomputed_simple_limits (q : SimpleEmployer × AtLimit) (v : Nat × Nat) :
    simpleDollars q = some v ↔
    q.2.plan ∈ [ArrangementV.simple401k,.simpleIRA] ∧ ∃ r, SimpleApplies q.1 r ∧
      (if r = .standard then v.1 = 16500 else v.1 = 110*16000/100) ∧
      LimitedCatchUp {q.2 with simple := r} v.2 := by
  simp only [simpleDollars,←automatic_before_election,←within_remaining_compensation]
  cases v; cases simpleRule q.1 <;> simp [usesSimple,simpleDollar] <;> grind

def ageCap (age : Nat) : AtLimit :=
  ⟨age,.simple401k,.automatic,true,true,true,92000,17600,false⟩
end TaxLaw.RetirementLaw
