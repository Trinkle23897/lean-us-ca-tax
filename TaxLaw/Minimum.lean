import TaxLaw.Capital
import California.Income

/-! The credit on a 2025 return uses 2024 rates for the exclusion-only
    hypothetical, and 2025 liability and prior-ranking credits for its use.
    Whole dollars are rounded at form lines. Rates outside these two years
    are never inferred. §53 also governs the generic multi-year balance below. -/
namespace TaxLaw.Minimum
open TaxCode.Individual Lean

inductive Regime where
  | federalPerson | federalCompany | californiaPerson | californiaCompany
  deriving DecidableEq, Repr, ToJson, FromJson

-- §53(d)(1)(B)(ii). Classification of a tax item under the cited provision
-- and the recalculation of tentative tax using only those items are distinct.
def exclusion (sectionNo : Nat) (part : String) (item : Nat) :=
  (sectionNo == 56 && part == "b" && item == 1) ||
  (sectionNo == 57 && part == "a" && (item == 1 || item == 5 || item == 7))

def since : Regime → Nat
  | .federalCompany => 2023
  | _ => 1987

def adjusted (r : Regime) (imposed hypothetical : Nat) : Int :=
  match r with
  | .federalCompany | .californiaCompany => imposed
  | _ => (imposed : Int) - hypothetical

structure Year where
  began : Nat  -- year in which the taxable year began
  imposed : Nat
  hypothetical : Nat
  allowable : Nat
  deriving Repr, ToJson, FromJson

-- For federal corporations §53(e)(1) modifies (b)(1) only. Credits
-- subtracted in (b)(2) must belong to the same applicable regime.
def entry (r : Regime) (current : Nat) (y : Year) : Int :=
  if since r ≤ y.began ∧ y.began < current then
    adjusted r y.imposed y.hypothetical - y.allowable else 0

def balance (r : Regime) (current : Nat) (rows : List Year) : Int :=
  (rows.map (entry r current)).sum

theorem out_of_period (r : Regime) (current : Nat) (y : Year)
    (h : y.began < since r ∨ current ≤ y.began) : entry r current y = 0 := by
  unfold entry; split <;> omega

theorem combine_years (r : Regime) (t : Nat) (xs ys : List Year) :
    balance r t (xs ++ ys) = balance r t xs + balance r t ys := by simp [balance]

/-- The eligibility class of each other credit is an input under §53(c),
    RTC §§17039, 17063 or 23453. Do not subtract the credit being calculated. -/
structure Other where
  amount : Nat
  usSubpart : String
  belowTentative : Bool
  ca17039a7 : Bool

def before (r : Regime) (c : Other) : Bool :=
  match r with
  | .californiaPerson => !c.belowTentative && !c.ca17039a7
  | .californiaCompany => !c.belowTentative
  | _ => ["A","B","D","E","F"].contains c.usSubpart

def headroom (r : Regime) (regular credits beat tentative : Nat) :=
  (regular + if r = .federalCompany then beat else 0) - credits - tentative

theorem california_override (c : Other) (a b e t : Nat) :
    (c.belowTentative = true → before .californiaPerson c = false ∧ before .californiaCompany c = false) ∧
    (c.ca17039a7 = true → before .californiaPerson c = false) ∧
    headroom .californiaCompany a b e t = a - b - t ∧
    headroom .federalCompany a b e t = a + e - b - t := by
  unfold before headroom; grind

structure Credit where
  starting : Nat
  allowed : Nat
  remaining : Nat
  deriving Repr, DecidableEq, ToJson

def credit (available : Int) (room : Nat) : Credit :=
  let k := min available.toNat room
  ⟨available.toNat,k,available.toNat - k⟩

theorem credit_used_once (a : Int) (room : Nat) :
    let c := credit a room
    c.allowed + c.remaining = a.toNat ∧ c.allowed ≤ room ∧
      (c.allowed = 0 ↔ a ≤ 0 ∨ room = 0) := by
  simp only [credit]; omega

theorem personal_line (a : Nat) (regular : Int) (tmt : Nat) :
    (credit a (regular - tmt).toNat).allowed = Capital.minimumCredit a regular tmt := by
  unfold credit Capital.minimumCredit; simp only; omega

structure Account where
  imposed : Nat
  exclusionOnly : Nat
  adjustedNet : Int
  beforeFloor : Int
  available : Nat
  deriving Repr, DecidableEq, ToJson

-- 8801 lines 18–21, FTB 3510 lines 30–32. The first subtraction is SIGNED.
def openAccount (r : Regime) (imposed ex brought extra : Nat) : Account :=
  let net := adjusted r imposed ex
  let amount := net + brought + extra
  ⟨imposed,ex,net,amount,amount.toNat⟩

theorem negative_difference (r : Regime) (amt ex brought legacy : Nat)
    (person : r = .federalPerson ∨ r = .californiaPerson) (negative : amt < ex) :
    (openAccount r amt ex brought legacy).available = (brought + legacy) - (ex - amt) := by
  rcases person with rfl | rfl <;> simp only [openAccount, adjusted] <;> omega

def pct (amount rate : Nat) := (amount*rate+50)/100

def limits2024 (ca : Bool) (f : Filing) : Nat × Nat :=
  if ca then
    match f with
    | .mfj | .qss => (120065,450238)
    | .mfs => (60029,225115)
    | _ => (90048,337678)
  else
    match f with
    | .mfj | .qss => (133300,1218700)
    | .mfs => (66650,609350)
    | _ => (85700,609350)

def income2024 (ca : Bool) (f : Filing) (raw : Int) :=
  let i := raw.toNat
  let (size,start) := limits2024 ca f
  if f = Filing.mfs then i + min size (pct (i - (start + 4*size)) 25) else i

def excess2024 (ca : Bool) (f : Filing) (raw : Int) (childEarned : Option Nat) :=
  let i := income2024 ca f raw
  let (size,start) := limits2024 ca f
  let free := size - pct (i - start) 25
  let available := if ca then (childEarned.map (fun e => min free (9450+e))).getD free else free
  i - available

theorem below_zero (ca : Bool) (f : Filing) (raw : Int) (child : Option Nat) (h : raw ≤ 0) :
    excess2024 ca f raw child = 0 := by
  have z : raw.toNat = 0 := by omega
  simp [excess2024, income2024, z, pct]

theorem example8801 : income2024 false .mfs 895950 = 900950 := by decide +kernel

def ordinary2024 (f : Filing) (n : Nat) :=
  let cap := if f = .mfs then 116300 else 232600
  (26*min n cap + 28*(n-cap) + 50)/100

def gainLimits2024 : Filing → Int × Int
  | .mfj | .qss => (94050,583750)
  | .mfs => (47025,291850)
  | .single => (47025,518900)
  | .hoh => (63000,551350)

/-- Investment-interest and §911 adjustments to the 2024 Schedule D /
    qualified dividend worksheets must already be reflected on these lines. -/
structure PartIII where
  line28 : Nat
  line30 : Nat
  line35 : Nat
  line42 : Nat
  deriving Repr, ToJson, FromJson

def preferential (f : Filing) (line27 : Nat) (v : PartIII) :=
  let (z,m) := gainLimits2024 f
  let l36 := max 0 (z - v.line35)
  let b := Capital.allocate line27 v.line28 v.line30 l36 (m-l36-v.line42)
  let combined := ordinary2024 f b.ordinary.toNat + pct b.fifteen.toNat 15 +
    pct b.twenty.toNat 20 + pct b.twentyFive.toNat 25
  min (ordinary2024 f line27) combined

theorem rates_bounded (f : Filing) (n : Nat) (v : PartIII) :
    preferential f n v ≤ ordinary2024 f n := by unfold preferential; exact Nat.min_le_left _ _

structure USD where
  base1Plus2e : Int
  signedExclusions : Int
  creditNolDeduction : Nat
  partIII : Option PartIII
  foreignStackingWorksheet2c : Nat
  foreignCreditExclusions : Nat
  tentative6251Line9 : Nat
  regular6251Line10 : Nat
  carried8801Line26 : Nat
  unallowedElectricVehicle : Nat
  deriving Repr, ToJson, FromJson

def usFor2025 (f : Filing) (x : USD) : Account :=
  let te := excess2024 false f (x.base1Plus2e + x.signedExclusions - x.creditNolDeduction) none
  let stack := x.foreignStackingWorksheet2c
  let tax := match x.partIII with
    | none => ordinary2024 f (te+stack)
    | some v => preferential f (te+stack) v
  let tmt := tax - ordinary2024 f stack - x.foreignCreditExclusions
  openAccount .federalPerson (x.tentative6251Line9 - x.regular6251Line10)
    (tmt - x.regular6251Line10) x.carried8801Line26 x.unallowedElectricVehicle

structure State where
  sum15To18 : Int
  signedExclusions : Int
  creditNolDeduction : Nat
  limitedChildEarnings : Option Nat
  tentativeP24 : Nat
  regularP25 : Nat
  creditsAgainstPriorAMT : Nat
  carryPriorP10d : Nat
  deriving Repr, ToJson, FromJson

def caFor2025 (f : Filing) (x : State) : Account :=
  let te := excess2024 true f (x.sum15To18 + x.signedExclusions - x.creditNolDeduction) x.limitedChildEarnings
  openAccount .californiaPerson (x.tentativeP24 - x.regularP25)
    (pct te 7 - x.regularP25) x.carryPriorP10d 0

-- FTB Tax News Flash 2026-02. Do not net old Section C credits from imposed AMT.
theorem corrected3510 (f : Filing) (x : State) (k : Nat) :
    caFor2025 f {x with creditsAgainstPriorAMT := k} = caFor2025 f x := by rfl

theorem correction_difference (f : Filing) (x : State) :
    let c := caFor2025 f x
    let old := (c.beforeFloor - x.creditsAgainstPriorAMT).toNat
    c.available - old = min c.available x.creditsAgainstPriorAMT := by
  simp only [caFor2025, openAccount]; omega

structure Prior where
  federal : USD
  california : State
  deriving Repr, ToJson, FromJson

def verify (f : Filing) (x : Prior) : Except String Unit := do
  if x.federal.partIII.any (fun p => p.line28 > p.line30) then
    throw "Form 8801 line 28 exceeds line 30"
  if x.california.creditsAgainstPriorAMT > (caFor2025 f x.california).imposed then
    throw "2024 CA credits against AMT exceed the gross AMT"
  if f == .mfj && x.california.limitedChildEarnings.isSome then
    throw "FTB 3510 child limitation excludes joint returns"

def stateRoom (c : California.Claims) (care regular tentative : Int) :=
  let other := California.creditsUsed {c with priorAMT := 0} care 0 regular tentative 0
  (regular - other.aboveTMT - tentative).toNat

theorem state_line (c : California.Claims) (care below reg tmt source : Int) :
    (California.creditsUsed c care below reg tmt source).aboveTMT =
    (California.creditsUsed {c with priorAMT := 0} care below reg tmt source).aboveTMT +
      (credit c.priorAMT (stateRoom c care reg tmt)).allowed := by
  simp only [credit, stateRoom, California.creditsUsed, California.aboveMinimum, California.pos]
  omega
end TaxLaw.Minimum
