import TaxLaw.DifferentCatchUpLimits
namespace TaxLaw.RetirementLaw
open Lean
open California (Date)
deriving instance Repr,ToJson,FromJson for Pension.Secure

/-- Exact federal target, including the paragraph specified for
    section 117. Section 109 has the wider §414(v) target. -/
inductive ChangeTarget where
  | ira219b5C | catch414v2 | elsewhere414v | other
  deriving Repr, DecidableEq, ToJson, FromJson
structure SecureAct where
  part : CoverPart
  amendmentInDivisionTOfPL117328 : Nat
  provisionAmended : ChangeTarget
  separateOverride : Bool
  deriving Repr, ToJson, FromJson

def enactChange (q : SecureAct) : Pension.Secure :=
  if q.part == .other || q.separateOverride then .other
  else
    match q.amendmentInDivisionTOfPL117328, q.provisionAmended with
    | 108, .ira219b5C => .iraIndex108
    | 109, .catch414v2 | 109, .elsewhere414v => .higher109
    | 117, .catch414v2 => .simple117
    | _, _ => .other

def InPart (q : SecureAct) := q.part ≠ .other ∧ ¬q.separateOverride
def AmendmentTargets (q : SecureAct) (r : Pension.Secure) :=
  (r = .iraIndex108 ↔ InPart q ∧ q.amendmentInDivisionTOfPL117328 = 108 ∧ q.provisionAmended = .ira219b5C) ∧
  (r = .higher109 ↔ InPart q ∧ q.amendmentInDivisionTOfPL117328 = 109 ∧
         q.provisionAmended ∈ [ChangeTarget.catch414v2,.elsewhere414v]) ∧
  (r = .simple117 ↔ InPart q ∧ q.amendmentInDivisionTOfPL117328 = 117 ∧ q.provisionAmended = .catch414v2)

theorem three_specific_amendments (q : SecureAct) (v : Pension.Secure) :
    some (enactChange q) = some v ↔ AmendmentTargets q v := by
  cases v <;> simp [enactChange,AmendmentTargets,InPart] <;> grind

/-- §219(b)(5)(C): increases before statutory rounding expressed
    as a numerator/denominator, independently for the two indices. -/
structure IndexIRA where
  year : Nat
  age : Nat
  ordinaryIncrease : Nat × Nat
  ageIncrease : Nat × Nat
  deriving Repr, ToJson, FromJson

def roundIncrease (base increment : Nat) (r : Nat × Nat) :=
  base + base*r.1/r.2/increment*increment

def indexIRA (x : IndexIRA) : Option Nat :=
  if x.year < 2008 || x.ordinaryIncrease.2==0 || x.ageIncrease.2==0 then none
  else some ((if x.year > 2008 then roundIncrease 5000 500 x.ordinaryIncrease else 5000) +
     if x.age < 50 then 0
     else if x.year > 2023 then roundIncrease 1000 100 x.ageIncrease else 1000)

def RoundsDown (base raw increment result : Nat) :=
  result % increment = 0 ∧ result ≤ base+raw ∧ base+raw < result+increment

theorem two_separate_indices (x : IndexIRA) (n : Nat) :
    indexIRA x = some n ↔ 2008 ≤ x.year ∧
      0 < x.ordinaryIncrease.2 ∧ 0 < x.ageIncrease.2 ∧ ∃ a b,
      RoundsDown 5000 (if x.year ≤ 2008 then 0 else 5000*x.ordinaryIncrease.1/x.ordinaryIncrease.2) 500 a ∧
      RoundsDown 1000 (if x.year ≤ 2023 then 0 else 1000*x.ageIncrease.1/x.ageIncrease.2) 100 b ∧
      n = a + if x.age < 50 then 0 else b := by
  have e (raw v : Nat) : RoundsDown 5000 raw 500 v ↔ v = 5000+raw/500*500 := by
    unfold RoundsDown; omega
  have s (raw v : Nat) : RoundsDown 1000 raw 100 v ↔ v = 1000+raw/100*100 := by
    unfold RoundsDown; omega
  simp [indexIRA,e,s,roundIncrease]
  grind

/-- RTC §17501.8(b). One entry per taxpayer in the available
    data, aggregating disjoint contributions that would otherwise
    be included. Do not infer unobserved totals. -/
structure LaoEstimate where
  taxpayerCount : Nat
  dollarValue : Nat
  missingObservations : Nat
  reportBy : Date
  governmentCodeSection : Nat
  deriving Repr, DecidableEq, ToJson, FromJson

def estimate109 (contributionsByTaxpayer : List (Option Nat)) : LaoEstimate :=
  let observed := contributionsByTaxpayer.filterMap id
  ⟨(observed.filter (· > 0)).length,observed.sum,contributionsByTaxpayer.length-observed.length,
      ⟨2029,10,1⟩,9795⟩

theorem available_indicators (l : List (Option Nat)) (v : LaoEstimate) :
    some (estimate109 l) = some v ↔
    v.taxpayerCount = (l.filter (fun k => k.any (· > 0))).length ∧
    v.dollarValue = (l.map (fun k => k.getD 0)).sum ∧ v.missingObservations = l.count none ∧
    v.reportBy = ⟨2029,10,1⟩ ∧ v.governmentCodeSection=9795 := by
  have d : ((l.filterMap id).filter (· > 0)).length =
      (l.filter (fun k => k.any (· > 0))).length ∧
      (l.filterMap id).sum = (l.map (fun k => k.getD 0)).sum ∧
      (l.filterMap id).length + l.count none = l.length := by
    induction l with
    | nil => simp
    | cons a as ih =>
      cases a with
      | none => simp at *; omega
      | some n => by_cases z : 0 < n <;> simp [z] at * <;> omega
  cases v; simp [estimate109,d.1,d.2.1]; grind
end TaxLaw.RetirementLaw
