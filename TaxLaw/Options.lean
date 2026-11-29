import TaxLaw.BusinessDays

namespace TaxLaw.ISO
open California Lean
/-! IRC §§ 83, 421, 422 and 56(b)(3). An individual employee, one ordinary
    grant and one exercise. Per-share amounts are whole dollars. Dates on
    which a nonexistent anniversary would matter require separate review. -/

def afterMonths (d : Date) (n : Nat) : Date :=
  let m := d.month - 1 + n
  ⟨d.year + m/12, m%12 + 1, d.day⟩

def within (d : Date) (months : Nat) (last : Date) : Bool :=
  let cutoff := afterMonths d months
  cutoff.valid && d.stamp ≤ last.stamp && last.stamp ≤ cutoff.stamp

structure Grant where
  employmentPurpose : Bool
  issuerAndStockInEmployerGroup : Bool
  planSharesAndEmployeesSpecified : Bool
  adopted : Date
  shareholdersApproved : Date
  granted : Date
  firstExercisable : Date
  expiry : Date
  strike : Nat
  grantFMV : Nat
  goodFaithValuationError : Bool
  lifetimeExerciseByEmployeeOnly : Bool
  transferableOnlyAtDeath : Bool
  votingPowerOverTenPercentAfterAttribution : Bool
  optedOut : Bool
  election83i : Bool
  /-- Grant-date value, including unexercised, earlier in grant order and first
      exercisable in the same year across all plans in the employer group. -/
  priorFirstExercisableValue : Nat
  deriving Repr, FromJson, ToJson

def priceTerm (g : Grant) : Bool :=
  if g.votingPowerOverTenPercentAfterAttribution then
    10*g.strike ≥ 11*g.grantFMV && within g.granted 60 g.expiry
  else
    (g.strike ≥ g.grantFMV || g.goodFaithValuationError) && within g.granted 120 g.expiry

def plan (g : Grant) : Bool :=
  let early := if g.adopted.stamp ≤ g.shareholdersApproved.stamp then g.adopted
    else g.shareholdersApproved
  g.employmentPurpose && g.issuerAndStockInEmployerGroup &&
  g.planSharesAndEmployeesSpecified && g.lifetimeExerciseByEmployeeOnly &&
  g.transferableOnlyAtDeath && !g.optedOut && !g.election83i &&
  (within g.adopted 12 g.shareholdersApproved || within g.shareholdersApproved 12 g.adopted) &&
  within early 120 g.granted && g.adopted.stamp ≤ g.granted.stamp && priceTerm g

def room (prior : Nat) := 100000 - prior

def sharesWithinLimit (prior fmv shares : Nat) : Nat :=
  if fmv = 0 then shares else min shares (room prior / fmv)

theorem limit_iff (prior fmv shares : Nat) :
    sharesWithinLimit prior fmv shares = shares ↔ shares * fmv ≤ room prior := by
  unfold sharesWithinLimit
  by_cases h : fmv = 0
  · simp [h]
  · rw [ite_eq_right h, ← Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero h)]
    omega

theorem large_owner (g : Grant) (owner : g.votingPowerOverTenPercentAfterAttribution = true) :
    priceTerm g = true ↔ 10*g.strike ≥ 11*g.grantFMV ∧ within g.granted 60 g.expiry = true := by
  simp [priceTerm, owner]

theorem excluded_plan (g : Grant) (e : g.election83i = true ∨ g.optedOut = true) :
    plan g = false := by
  rcases e with h | h <;> simp [plan, h]

def employment (fromGrant : Bool) (last exercise : Date) (disabled : Bool) : Bool :=
  fromGrant && (last.stamp ≥ exercise.stamp || within last (if disabled then 12 else 3) exercise)

theorem disability (last exercise : Date) (earlier : last.stamp < exercise.stamp) :
    employment true last exercise true = within last 12 exercise ∧
    employment true last exercise false = within last 3 exercise := by
  simp [employment, Nat.not_le.mpr earlier]

structure Vest where
  /-- Earliest date transferable or no longer subject to substantial risk
      of forfeiture. FMV disregards lapse restrictions. -/
  day : Date
  fmv : Nat
  deriving Repr, ToJson, FromJson, DecidableEq

structure Sale where
  day : Date
  shares : Nat
  /-- Total proceeds from a sale with no fees, with recognizable loss. -/
  price : Nat
  deriving Repr, ToJson, FromJson

structure Exercise where
  grant : Grant
  /-- Full size of the tranche before any exercises. -/
  firstExercisableShares : Nat
  continuousEmploymentFromGrant : Bool
  lastEmployment : Date
  disabled22e3 : Bool
  exercised : Date
  shares : Nat
  optionCostPerShare : Nat
  valueAtExercise : Nat
  rightsFree : Option Vest
  filed83b : Option Date
  holidays83b? : Option (List Date) := none
  /-- The model requires direct transfers at exercise, no modification,
      tacking, death, forfeiture, cancellation, restricted sale, excluded
      disposition, unusual basis, cross-border allocation or wash sale. -/
  sales2025 : List Sale
  deriving Repr, ToJson, FromJson

-- Treas. Reg. §1.83-2(b) permits a filing before transfer. The
-- statement must identify this actual transfer. Beyond the weekend
-- extension, reliance on a holiday requires the applicable calendar.
def timely83b (transferred filed : Date) (holidays : List Date) : Bool :=
  let last := Statute.plusDays 30 transferred
  transferred.valid && filed.valid && holidays.all Date.valid &&
    (filed.stamp ≤ last.stamp ||
     (Returns.following last holidays).any fun d => filed.stamp ≤ d.stamp)

def recognition (x : Exercise) : Except String (Option Vest) := do
  if let some v := x.rightsFree then
    if !v.day.valid || v.day.stamp < x.exercised.stamp ||
       (v.day == x.exercised && v.fmv != x.valueAtExercise) then
      throw "Inconsistent ISO vesting date or valuation"
  if let some d := x.filed83b then
    if !timely83b x.exercised d (x.holidays83b?.getD []) then
      throw "Review section 83(b) filing date, applicable legal holidays or special relief."
    return some ⟨x.exercised, x.valueAtExercise⟩
  return x.rightsFree

def vestedSpread (cost : Nat) (v : Option Vest) : Nat :=
  match v with
  | some event => if event.day.year ≤ 2025 then event.fmv - cost else 0
  | none => 0

def addback (cost shares : Nat) (v : Option Vest) :=
  if v.map (·.day.year) = some 2025 then shares * vestedSpread cost v else 0

theorem restricted_deferred (cost shares : Nat) :
    addback cost shares none = 0 ∧ vestedSpread cost none = 0 := by simp [addback, vestedSpread]

theorem first_recognition (cost held : Nat) (v : Vest) (hr : v.day.year = 2025) :
    addback cost held (some v) = held * (v.fmv - cost) := by simp [addback, vestedSpread, hr]

def qualifies (grant transfer sale : Date) : Bool :=
  sale.stamp > (afterMonths grant 24).stamp && sale.stamp > (afterMonths transfer 12).stamp

theorem holding_iff (g e s : Date) :
    qualifies g e s = true ↔ (afterMonths g 24).stamp < s.stamp ∧
      (afterMonths e 12).stamp < s.stamp := by simp [qualifies]

structure Disposed where
  qualified : Bool
  longTerm : Bool
  wages : Nat
  gain : Int
  amtWages : Nat
  amtGain : Int
  deriving Repr, ToJson, DecidableEq

def dispose (q lt sameYear : Bool) (cost spread proceeds : Nat) : Disposed :=
  let pay := if q then 0 else min spread (proceeds - cost)
  let gain := (proceeds : Int) - cost - pay
  ⟨q, lt, pay, gain, if sameYear then pay else 0,
    if sameYear then gain else (proceeds : Int) - cost - spread⟩

theorem income_balance (q lt same : Bool) (cost spread proceeds : Nat) :
    let d := dispose q lt same cost spread proceeds
    d.wages + d.gain = (proceeds : Int) - cost ∧
    (d.amtWages : Int) + d.amtGain + (if same then 0 else (spread : Int)) = d.wages + d.gain := by
  cases same <;> simp [dispose] <;> omega

theorem disqualifying_cap (lt same : Bool) (cost spread sale : Nat) :
    let d := dispose false lt same cost spread sale
    d.wages ≤ spread ∧ d.wages ≤ sale - cost ∧
    (sale ≤ cost → d.wages = 0) := by simp [dispose]; omega

theorem same_year (q lt : Bool) (cost spread proceeds : Nat) :
    let d := dispose q lt true cost spread proceeds
    d.amtWages = d.wages ∧ d.amtGain = d.gain := by simp [dispose]

theorem qualified_sale (lt : Bool) (cost spread sale : Nat) :
    let d := dispose true lt false cost spread sale
    d.wages = 0 ∧ d.gain = (sale : Int) - cost ∧ d.amtGain = d.gain - spread := by
  simp [dispose]

structure Effects where
  sales : List Disposed := []
  exerciseAddition : Nat := 0
  heldRegularBasis : Nat := 0
  heldAMTBasis : Nat := 0
  deriving ToJson, Repr, Inhabited

def calculate (x : Exercise) : Except String Effects := do
  let g := x.grant
  if ![g.adopted, g.shareholdersApproved, g.granted, g.firstExercisable,
      g.expiry, x.exercised, x.lastEmployment].all Date.valid ||
      x.exercised.year > 2025 || g.granted.stamp > g.firstExercisable.stamp ||
      g.firstExercisable.stamp > x.exercised.stamp || x.exercised.stamp > g.expiry.stamp ||
      x.lastEmployment.stamp < g.granted.stamp || g.shareholdersApproved.stamp > x.exercised.stamp then
    throw "Check ISO dates and actual plan approval"
  if !plan g || !employment x.continuousEmploymentFromGrant x.lastEmployment x.exercised x.disabled22e3 then
    throw "Statutory option conditions unresolved or failed. Review nonstatutory treatment."
  if x.shares = 0 || x.shares > x.firstExercisableShares then throw "Invalid share count"
  let iso := sharesWithinLimit g.priorFirstExercisableValue g.grantFMV x.firstExercisableShares
  if iso < x.firstExercisableShares then
    throw s!"422(d) covers at most {iso} shares. Allocate exercise between ISO and nonstatutory tranches."
  let v ← recognition x
  let sold := (x.sales2025.map Sale.shares).sum
  if sold > x.shares || x.sales2025.any (fun s =>
      s.shares == 0 || !s.day.valid2025 || s.day.stamp < x.exercised.stamp) then
    throw "Invalid ISO sale quantity or date"
  if sold > 0 && (x.rightsFree.map Vest.day != some x.exercised ||
      !(afterMonths x.exercised 12).valid || !(afterMonths g.granted 24).valid) then
    throw "Restricted-stock sale or holding period needs review"
  let cost := g.strike + x.optionCostPerShare
  let spread := vestedSpread cost v
  let sales := x.sales2025.map fun s =>
    dispose (qualifies g.granted x.exercised s.day)
      (s.day.stamp > (afterMonths x.exercised 12).stamp)
      (x.exercised.year == 2025) (s.shares * cost) (s.shares * spread) s.price
  let held := x.shares - sold
  return ⟨sales, addback cost held v, held*cost, held*(cost+spread)⟩

end TaxLaw.ISO
