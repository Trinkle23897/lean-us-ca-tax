import TaxLaw.Income

namespace TaxLaw.Home
open TaxCode.Individual Lean

/-! §121 and RTC §17152. Whole-month method of Pub. 523. A sale of
    the entire principal dwelling, same ownership interval for qualified
    spouses, no separate business portion or §1231 loss. Test periods,
    with one continuous ownership interval, must already be determined. -/
inductive Cause where | none | employment | health | unforeseen
  deriving Repr, DecidableEq, ToJson, FromJson

structure Occupant where
  livedMonths : Nat
  /-- Of the months of use, number also owned for the care facility rule. -/
  usedWhileOwned : Nat
  incapableOfSelfCare : Bool
  licensedCareWhileOwned : Nat
  /-- 24 or more if no exclusion in the last 2 years. -/
  sincePreviousExclusion : Nat
  peaceCorpsInFiveYears : Nat
  reason : Cause
  deriving Repr, ToJson, FromJson

def residence (p : Occupant) :=
  if p.incapableOfSelfCare && p.usedWhileOwned ≥ 12 then
    p.livedMonths + p.licensedCareWhileOwned else p.livedMonths

def requiredMonths (ca : Bool) (p : Occupant) :=
  if ca then 24 - min 18 p.peaceCorpsInFiveYears else 24

theorem peace_corps (p : Occupant) :
    requiredMonths false p = 24 ∧ 6 ≤ requiredMonths true p ∧ requiredMonths true p ≤ 24 := by
  simp [requiredMonths] <;> omega

def full (ca : Bool) (own : Nat) (p : Occupant) :=
  own ≥ requiredMonths ca p && residence p ≥ requiredMonths ca p &&
    p.sincePreviousExclusion ≥ 24

def numerator (ca : Bool) (own : Nat) (p : Occupant) :=
  if full ca own p then 24 else if p.reason == .none then 0 else
  min 24 (min own (min (residence p) p.sincePreviousExclusion))

theorem partial_election (ca : Bool) (own : Nat) (p : Occupant)
    (notFull : full ca own p = false) (reason : p.reason ≠ .none) :
    numerator ca own p = min 24 (min own (min (residence p) p.sincePreviousExclusion)) := by
  simp [numerator, notFull, reason]

structure Survivor where
  death : Date
  jointTestsImmediatelyBefore : Bool
  unmarried : Bool
  deriving Repr, ToJson, FromJson

/-- Zero-based Gregorian day count. Nonqualified gain is allocated by
    days, independently of the whole-month exclusion eligibility tests. -/
structure Periods where
  /-- Days, using [acquisition, sale). The last three amounts are
      disjoint subsets of nonprincipalAfter2008. Duty and temporary
      absence days are the qualifying days within the statutory time
      limits. Larger periods need separate vacation/duty chronology. -/
  total : Nat
  nonprincipalAfter2008 : Nat
  afterLastUseWithinWindow : Nat
  qualifiedDuty : Nat
  temporaryForCause : Nat
  deriving ToJson, FromJson, Repr

def nonqualified (p : Periods) :=
  p.nonprincipalAfter2008 - p.afterLastUseWithinWindow -
    p.qualifiedDuty - p.temporaryForCause

theorem absences (p : Periods) (h : p.nonprincipalAfter2008 ≤
    p.afterLastUseWithinWindow + p.qualifiedDuty + p.temporaryForCause) :
    nonqualified p = 0 := by unfold nonqualified; omega

structure Basis where
  adjusted : Nat
  allowedDepreciationAfterMay061997 : Nat
  deriving Repr, ToJson, FromJson

structure Sale where
  sold : Date
  acquired : Date
  acquiredIn1031 : Bool
  optedOut : Bool
  expatriate877 : Bool
  ownedInWindow : Nat
  head : Occupant
  spouse : Option Occupant
  surviving : Option Survivor
  periods : Periods
  grossProceeds : Nat
  sellingExpenses : Nat
  federal : Basis
  state : Basis
  deriving Repr, ToJson, FromJson

def disallow (s : Sale) := s.optedOut || s.expatriate877 ||
  (s.acquiredIn1031 && s.sold.stamp < (ISO.afterMonths s.acquired 60).stamp)

def survivor (s : Sale) :=
  s.surviving.any (fun v => v.unmarried && v.jointTestsImmediatelyBefore && ISO.within v.death 24 s.sold)

def limit (ca : Bool) (s : Sale) :=
  if disallow s then 0 else
  let terms := numerator ca s.ownedInWindow s.head
  let other := match s.spouse with
    | some spouse => numerator ca s.ownedInWindow spouse
    | none => if survivor s then terms else 0
  (250000*(terms+other)+12)/24

theorem joint_cap (state : Bool) (s : Sale) (sp : Occupant)
    (joint : s.spouse = some sp) (allowed : disallow s = false)
    (h : full state s.ownedInWindow s.head = true) (p : full state s.ownedInWindow sp = true) :
    limit state s = 500000 := by simp [limit, allowed, joint, numerator, h, p]

theorem federal_election_binds (s : Sale) (elect : s.optedOut = true) :
    limit false s = 0 ∧ limit true s = 0 := by simp [limit, disallow, elect]

theorem exchange_lockout (s : Sale) (exchange : s.acquiredIn1031 = true)
    (early : s.sold.stamp < (ISO.afterMonths s.acquired 60).stamp) (ca : Bool) :
    limit ca s = 0 := by simp [limit, disallow, exchange, early]

structure Taxed where
  limit : Nat
  gain : Nat
  personalLossNotDeductible : Nat
  depreciationGain : Nat
  nonqualifyingGain : Nat
  excluded : Nat
  recognized : Nat
  deriving Repr, ToJson

def allocated (residual : Nat) (p : Periods) :=
  (residual * nonqualified p + p.total/2)/p.total

def compute (s : Sale) (ca : Bool) : Taxed :=
  let basis := if ca then s.state else s.federal
  let cost := s.sellingExpenses + basis.adjusted
  let gain := s.grossProceeds - cost
  let dep := min gain basis.allowedDepreciationAfterMay061997
  let residual := gain - dep
  let unqualified := min residual (allocated residual s.periods)
  let cap := limit ca s
  let excluded := min cap (residual-unqualified)
  ⟨cap,gain,cost-s.grossProceeds,dep,unqualified,excluded,gain-excluded⟩

theorem order_and_balance (s : Sale) (ca : Bool) :
    let x := compute s ca
    x.depreciationGain + x.nonqualifyingGain ≤ x.recognized ∧
      x.recognized + x.excluded = x.gain ∧ x.excluded ≤ limit ca s ∧
      (x.personalLossNotDeductible > 0 → x.recognized = 0) := by
  simp only [compute]; omega

def validate (s : Sale) (f : Filing) : Except String Unit := do
  if !s.sold.valid2025 || !s.acquired.valid || s.sold.stamp < s.acquired.stamp ||
      !(ISO.afterMonths s.acquired 12).valid || !(ISO.afterMonths s.acquired 60).valid ||
      s.spouse.isSome != (f == .mfj) || (s.surviving.isSome && (f == .mfj || f == .mfs)) then
    throw "Review home ownership, dates and filing status"
  if let some v := s.surviving then
    if !v.death.valid || !(ISO.afterMonths v.death 24).valid || v.death.stamp > s.sold.stamp then
      throw "Invalid surviving-spouse dates"
  let m := s.periods
  let fullMonths := (12*s.sold.year+s.sold.month) - (12*s.acquired.year+s.acquired.month) -
    (if s.sold.day < s.acquired.day then 1 else 0)
  if m.total = 0 || m.total ≠ ordinal s.sold - ordinal s.acquired ||
      s.ownedInWindow ≠ min 60 fullMonths ||
      m.nonprincipalAfter2008 > min m.total (ordinal s.sold - ordinal ⟨2009,1,1⟩) ||
      m.afterLastUseWithinWindow > 1827 || m.qualifiedDuty > 3650 || m.temporaryForCause > 730 ||
      m.afterLastUseWithinWindow + m.qualifiedDuty + m.temporaryForCause > m.nonprincipalAfter2008 then
    throw "Review disjoint nonqualified use periods"
  for occupant in s.head :: s.spouse.toList do
    if occupant.livedMonths + occupant.licensedCareWhileOwned > 60 ||
        occupant.usedWhileOwned > occupant.livedMonths ||
        occupant.livedMonths - occupant.usedWhileOwned > 60 - s.ownedInWindow ||
        28*occupant.usedWhileOwned + m.nonprincipalAfter2008 > m.total ||
        occupant.usedWhileOwned + occupant.licensedCareWhileOwned > s.ownedInWindow ||
        occupant.peaceCorpsInFiveYears > 60 then
      throw "Review 5-year ownership and principal residence facts"

structure Amounts where
  federal : Taxed
  california : Taxed
  deriving Repr, ToJson

/-- The household excludes this transaction. Isolated capital gains,
    identical AMT basis, ordinary straight-line depreciation only. -/
def includeSale (x : Personal.Input) (s : Sale) : Except String (Amounts × Personal.Input) := do
  let r := x.base
  let h := r.household
  validate s h.filing
  if r.california.residence.source?.isSome || h.shortTermGains < 0 || h.longTermGains < 0 ||
      x.option.isSome || x.otherFederalAMTGains != {} ||
      x.classes.collectiblesLessLongLossCarry < 0 || x.alternativeClasses.collectiblesLessLongLossCarry < 0 then
    throw "Review source, differing AMT basis or capital loss effects on the home sale"
  let us := compute s false
  let ca := compute s true
  let long := s.sold.stamp > (ISO.afterMonths s.acquired 12).stamp
  if !long && us.depreciationGain > 0 then throw "Review ordinary depreciation recapture"
  let h' := if long then {h with longTermGains := h.longTermGains + us.recognized}
    else {h with shortTermGains := h.shortTermGains + us.recognized}
  let a := r.california.adjustments
  let adj := {a with
    otherAdditions := a.otherAdditions + (ca.recognized - us.recognized),
    otherSubtractions := a.otherSubtractions + (us.recognized - ca.recognized)}
  let update := fun (cl : Personal.Classes) => {cl with unrecaptured := cl.unrecaptured + us.depreciationGain}
  return (⟨us,ca⟩, {x with
    base := {r with household := h', california := {r.california with adjustments := adj}},
    classes := update x.classes, alternativeClasses := update x.alternativeClasses})

end TaxLaw.Home
