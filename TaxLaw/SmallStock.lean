import TaxLaw.Options

namespace TaxLaw.QSBS
open California Lean
/-! Direct, original-issue stock, one 2025 disposition for this issuer.
    No §1045, special basis, hedging, gift, conversion or tacked periods.
    Values include statutory look-throughs. They must be established outside
    this model. No percentage is assigned to "substantially all". -/

inductive Issuer where
  | domesticC | foreign | notC | discOrFormer | ric | reit | remic | cooperative
  deriving DecidableEq, Repr, ToJson, FromJson
inductive Acquisition where
  | money | nonStockProperty | services | underwriting | exchangedStock | secondary
  deriving DecidableEq, Repr, ToJson, FromJson
inductive Business where
  | other | listedServices | reputationOrSkill | bankingOrSimilar
  | farming | depletableProducts | hotelRestaurantOrSimilar
  deriving DecidableEq, Repr, ToJson, FromJson

structure AssetPeriod where
  type : Issuer
  specializedSBIC : Bool
  total : Nat
  liabilities : Nat
  active : List (Business × Nat)
  /-- Includes qualified working capital and R&D reserves expected within 2 years. -/
  workingCapital : Nat
  atLeastTwoYearsOld : Bool
  portfolioNonSubsidiaries : Nat
  inactiveRealEstate : Nat
  deriving Repr, FromJson, ToJson

def working (p : AssetPeriod) :=
  if p.atLeastTwoYearsOld then min (2*p.workingCapital) p.total else 2*p.workingCapital

def activeAmount (p : AssetPeriod) :=
  ((p.active.filter (·.1 == .other)).map Prod.snd).sum

def active (p : AssetPeriod) : Bool :=
  p.type == .domesticC && (p.specializedSBIC ||
    (p.total > 0 && 5*(2*activeAmount p + working p) ≥ 8*p.total &&
     10*p.portfolioNonSubsidiaries ≤ p.total-p.liabilities &&
     10*p.inactiveRealEstate ≤ p.total))

theorem reserves_cap (p : AssetPeriod) (old : p.atLeastTwoYearsOld = true) :
    working p ≤ p.total := by simp only [working, old, ↓reduceIte]; omega

theorem waiver (p : AssetPeriod) (license : p.specializedSBIC = true) :
    active p = true ↔ p.type = .domesticC := by simp [active, license]

theorem active_iff (p : AssetPeriod) (h : p.specializedSBIC = false) :
    active p = true ↔ p.type = .domesticC ∧ p.total > 0 ∧
      8*p.total ≤ 5*(2*activeAmount p + working p) ∧
      10*p.portfolioNonSubsidiaries ≤ p.total-p.liabilities ∧ 10*p.inactiveRealEstate ≤ p.total := by
  simp [active, h, and_assoc]

inductive RedemptionReason where
  | ordinary
  | retirementOrTermination (servicesAsEmployeeOrDirector : Bool)
  | death (decedentDate : Date) (qualifyingHoldersAndSeller : Bool)
  | disabilityOrIncompetency | divorce1041c | serviceTransferUnderRegulation
  deriving Repr, ToJson, FromJson

def disregard (purchase : Date) : RedemptionReason → Bool
  | .ordinary => false
  | .retirementOrTermination connected => connected
  | .death date parties => parties && ISO.within date 45 purchase
  | _ => true

theorem death_window (d p : Date) (parties : Bool) :
    disregard p (.death d parties) = true ↔ parties = true ∧ ISO.within d 45 p = true := by
  simp [disregard]

structure Purchase where
  day : Date
  value : Nat
  paid : Nat
  related : Bool
  allOutstandingValueBefore : Nat
  relatedHoldingsBefore : Nat
  reason : RedemptionReason
  deriving Repr, ToJson, FromJson

def relevant (issue : Date) (related : Bool) (p : Purchase) : Bool :=
  let years := if related then 2 else 1
  (!related || p.related) && !disregard p.day p.reason &&
    issue.stamp - years*10000 ≤ p.day.stamp && p.day.stamp < issue.stamp + years*10000

theorem disregarded (issue : Date) (rel : Bool) (p : Purchase)
    (h : disregard p.day p.reason = true) : relevant issue rel p = false := by
  simp [relevant, h]

/-- 26 CFR 1.1202-2. Add ratios at each purchase, not a ratio of totals. -/
structure Totals where
  paid : Nat := 0
  value : Nat := 0
  num : Nat := 0
  den : Nat := 1
  deriving ToJson, Repr

def aggregate (issue : Date) (rel : Bool) (ps : List Purchase) : Totals :=
  (ps.filter (relevant issue rel)).foldl (fun t p =>
    let d := if rel then p.relatedHoldingsBefore else p.allOutstandingValueBefore
    ⟨t.paid + p.paid, t.value + p.value, t.num*d + t.den*p.value, t.den*d⟩) {}

def substantial (t : Totals) : Bool := t.paid > 10000 && 50*t.num > t.den

def barred (related all : Totals) (openingValue : Nat) : Bool :=
  substantial related || (substantial all && 20*all.value > openingValue)

theorem redemption_tests (r a : Totals) (v : Nat) :
    barred r a v = true ↔
    (10000 < r.paid ∧ r.den < 50*r.num) ∨
    (10000 < a.paid ∧ a.den < 50*a.num ∧ v < 20*a.value) := by
  simp [barred, substantial, and_assoc]

structure Stock where
  issued : Date
  sold : Date
  gain : Nat
  issueBasisForLimit : Nat
  priorUsed : Nat
  acquisition : Acquisition
  atIssue : Issuer
  groupMaximumBefore : Nat
  groupImmediatelyAfter : Nat
  reportingAgreement : Bool
  periods : List AssetPeriod
  periodsCoverSubstantiallyAll : Bool
  openingValueBeforeRedemptions : Nat
  purchases : List Purchase
  empowermentZoneGain : Bool
  offsettingShortPosition : Bool
  deriving Repr, ToJson, FromJson

def assetsLimit (issued : Date) := if issued.stamp ≤ 20250704 then 50000000 else 75000000

def issueTest (s : Stock) : Bool :=
  s.issued.stamp > 19930810 && s.atIssue == .domesticC && s.reportingAgreement &&
    (s.acquisition == .money || s.acquisition == .nonStockProperty || s.acquisition == .services) &&
    s.groupMaximumBefore ≤ assetsLimit s.issued && s.groupImmediatelyAfter ≤ assetsLimit s.issued

/-- Special-zone treatment and nonstandard acquisition dates are out of scope.
    For dates after July 4, 2025 this only models the holding tier. -/
inductive Tier where
  | unavailable | half | threeQuarters | full
  deriving DecidableEq, Repr, ToJson

def tier (buy sell : Nat) : Tier :=
  if buy > 20250704 then
    if sell ≥ buy + 50000 then .full
    else if sell ≥ buy + 40000 then .threeQuarters
    else if sell ≥ buy + 30000 then .half else .unavailable
  else if buy ≤ 19930810 || sell ≤ buy + 50000 then .unavailable
  else if buy ≤ 20090217 then .half
  else if buy ≤ 20100927 then .threeQuarters else .full

theorem old_holding (b s : Nat) (old : b ≤ 20250704) (issued : 19930810 < b) :
    tier b s ≠ .unavailable ↔ s > b + 50000 := by
  simp only [tier, show ¬ b > 20250704 by omega, ↓reduceIte]
  split <;> (try split) <;> (try split) <;> simp_all <;> omega

theorem new_holding (b s : Nat) (fresh : b > 20250704) :
    tier b s ≠ .unavailable ↔ s ≥ b + 30000 := by
  simp only [tier, fresh, ↓reduceIte]
  split <;> (try split) <;> (try split) <;> simp_all <;> omega

def oldLimit (separate : Bool) (prior basis : Nat) :=
  max ((if separate then 5000000 else 10000000) - prior) (10*basis)

theorem issuer_cap (separate : Bool) (prior basis gain : Nat) :
    gain ≤ oldLimit separate prior basis ↔
      gain ≤ (if separate then 5000000 else 10000000) - prior ∨ gain ≤ 10*basis := by
  unfold oldLimit; omega

def exclusion : Tier → Nat → Nat
  | .unavailable, _ => 0
  | .half, n => (n+1)/2
  | .threeQuarters, n => (3*n+2)/4
  | .full, n => n

structure Split where
  fraction : Tier := .unavailable
  eligible : Nat := 0
  excluded : Nat := 0
  rate28 : Nat := 0
  other : Nat := 0
  amtPreference : Nat := 0
  stateGain : Nat := 0
  deriving ToJson, Repr

def split (gain cap : Nat) (t : Tier) (pre20100928 : Bool) : Split :=
  let eligible := if t == .unavailable then 0 else min cap gain
  let e := exclusion t eligible
  ⟨t, eligible, e, eligible-e, gain-eligible, if pre20100928 then (7*e+50)/100 else 0, gain⟩

theorem balance (gain cap : Nat) (t : Tier) (old : Bool) :
    let r := split gain cap t old
    r.excluded + r.rate28 + r.other = r.stateGain ∧
      r.stateGain = gain ∧ r.excluded ≤ r.eligible ∧ r.eligible ≤ cap := by
  cases t <;> simp [split, exclusion] <;> omega

theorem preference (g limit : Nat) (t : Tier) :
    (split g limit t false).amtPreference = 0 ∧
    (split g limit t true).amtPreference = (7*(split g limit t true).excluded+50)/100 := by
  simp [split]

def checkDirect (s : Stock) : Except String Unit := do
  if !s.sold.valid2025 || !s.issued.valid || s.sold.stamp < s.issued.stamp ||
      (s.issued.month == 2 && s.issued.day == 29) then throw "Review actual stock holding dates"
  if s.offsettingShortPosition || s.empowermentZoneGain ||
      s.acquisition == .exchangedStock || s.acquisition == .secondary then
    throw "Resolve section 1202(a)(2), (f), (h), (j) or tacked holding periods separately"

/-- Shared by direct dispositions under §§1045 and 1202. The
    different holding horizons are applied by their callers. -/
def qualified (s : Stock) : Except String Bool := do
  if !issueTest s then return false
  if !s.periodsCoverSubstantiallyAll || s.periods.isEmpty then
    throw "Substantially-all holding interval and business facts must be established"
  for p in s.periods do
    if p.liabilities > p.total || p.workingCapital + (p.active.map Prod.snd).sum +
        p.portfolioNonSubsidiaries + p.inactiveRealEstate > p.total then
      throw "Review valuation and look-through of gross, net and active assets"
    if !active p then
      throw "Review whether the remaining qualifying periods still constitute substantially all"
  for p in s.purchases do
    if !p.day.valid || p.allOutstandingValueBefore = 0 || p.value > p.allOutstandingValueBefore ||
        (p.related && (p.relatedHoldingsBefore = 0 || p.value > p.relatedHoldingsBefore ||
          p.relatedHoldingsBefore > p.allOutstandingValueBefore)) then
      throw "Invalid redemption denominators"
    if let .death d _ := p.reason then
      if !d.valid || !(ISO.afterMonths d 45).valid then throw "Death exception needs review"
  let related := aggregate s.issued true s.purchases
  let all := aggregate s.issued false s.purchases
  return !barred related all s.openingValueBeforeRedemptions

def calculate (separate : Bool) (s : Stock) : Except String Split := do
  checkDirect s
  let t := tier s.issued.stamp s.sold.stamp
  if t == .unavailable || !issueTest s then
    return split s.gain 0 .unavailable false
  let valid ← qualified s
  let fraction := if valid then t else .unavailable
  return split s.gain (oldLimit separate s.priorUsed s.issueBasisForLimit) fraction
    (s.issued.stamp ≤ 20100927)

end TaxLaw.QSBS
