import TaxLaw.OptionalListed
namespace TaxLaw.OptionalSales
open Lean
open TaxCode.Individual

-- The year of BEGINNING of the taxable year controls §164(b)(7).
-- Keep all annual increases as exact integer multiples of 10⁻⁸.
-- Outside 2025 these are parameters of this enactment only.
def scale : Int := 100000000
def indexFactor (y : Nat) : Int :=
  let k := min 4 (y-2025)
  101^k * 100^(4-k)

def baseCap (y : Nat) : Int :=
  if 2025 ≤ y ∧ y < 2030 then 40000*indexFactor y else 10000*scale

def stepThreshold (y : Nat) : Int :=
  if 2025 ≤ y ∧ y < 2030 then 500000*indexFactor y else 0

theorem starts :
    baseCap 2025 = 40000*scale ∧ stepThreshold 2025 = 500000*scale ∧
    baseCap 2026 = 40400*scale ∧ stepThreshold 2026 = 505000*scale := by decide +kernel

theorem growth (y : Nat) (a : 2026 < y) (b : y < 2030) :
    baseCap y *100 = baseCap (y-1)*101 ∧
      stepThreshold y*100 = stepThreshold (y-1)*101 := by
  have h : y = 2027 ∨ y = 2028 ∨ y = 2029 := by omega
  rcases h with rfl | rfl | rfl <;> decide +kernel

def denom (f : Filing) : Int := if f = .mfs then 2 else 1

structure Limits where
  yearBegins : Nat
  status : Filing
  agi : Int
  excluded911 : Nat
  excluded931 : Nat
  excluded933 : Nat
  charges5d : Nat
  deriving Repr,ToJson,FromJson

def modified (x : Limits) := x.agi + x.excluded911 + x.excluded931 + x.excluded933

def reduction (s : Limits) : Int :=
  if 2025 ≤ s.yearBegins ∧ s.yearBegins < 2030 then
    3*max 0 (scale*modified s - stepThreshold s.yearBegins / denom s.status)
  else 0

def exactLimit (x : Limits) : Int :=
  max (10000*10*scale) (10*baseCap x.yearBegins - reduction x)

theorem sunset (x : Limits) (endGrowth : 2029 < x.yearBegins) :
    reduction x = 0 ∧ exactLimit x = 10000*10*scale := by
  have h : ¬(2025 ≤ x.yearBegins ∧ x.yearBegins < 2030) := by omega
  simp [exactLimit,reduction,baseCap,h,scale]

-- 2025 IRS worksheet, rounding each dollar entry to the nearest
-- dollar. Halve line 9 only AFTER applying the floor.
def cap2025 (f : Filing) (m : Int) : Int :=
  let thr := 500000 / denom f
  let dec := if m ≤ thr then 0 else roundDollar (30*(m-thr)) 100
  roundDollar (max 10000 (40000-dec)) (denom f)

theorem irs_equals_federal (f : Filing) (m : Int) :
    cap2025 f m = B.saltCap f m := by
  cases f <;> simp only [denom,cap2025,B.saltCap,B.saltLimitAmount,B.saltBase,
    B.saltThreshold,roundDollar,reduceCtorEq,↓reduceIte] <;> split <;> omega

theorem separate_floor (m : Int) :
    5000 ≤ cap2025 .mfs m ∧ cap2025 .mfs m ≤ 20000 ∧
    (m ≤ 250000 → cap2025 .mfs m = 20000) ∧
    (350000 ≤ m → cap2025 .mfs m = 5000) := by
  simp only [cap2025,denom,roundDollar,↓reduceIte]; split <;> omega

theorem regular_floor (f : Filing) (singleThreshold : f ≠ .mfs) (m : Int) :
    10000 ≤ cap2025 f m ∧ cap2025 f m ≤ 40000 ∧
    (m ≤ 500000 → cap2025 f m = 40000) ∧
    (600000 ≤ m → cap2025 f m = 10000) := by
  simp only [cap2025,denom,roundDollar,singleThreshold,↓reduceIte]; split <;> omega

structure Parameter where
  magi : Int
  fullBaseInHundredMillionths : Int
  capNumerator : Int
  capDenominator : Int
  form5e2025 : Option Nat
  deriving DecidableEq,ToJson,Repr

def parameters (s : Limits) : Except String Parameter :=
  if s.yearBegins < 2025 then .error "Parameters of P.L. 119-21 for tax years beginning after 2024 only"
  else .ok ⟨modified s,baseCap s.yearBegins,exactLimit s,10*scale*denom s.status,
    if s.yearBegins = 2025 then some (min s.charges5d (cap2025 s.status (modified s)).toNat) else none⟩

def param (year : Nat) (f : Filing) : Limits :=
  ⟨year,f,(if f = .mfs then 250000 else 500000),33000,17000,0,49000⟩
end TaxLaw.OptionalSales
