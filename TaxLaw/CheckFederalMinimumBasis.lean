import TaxLaw.StatutoryCheck
import TaxLaw.AnnualMinimumBrackets
import TaxLaw.CheckFederalPersonalRates

namespace TaxLaw.CheckFederalMinimumBasis
open Lean StatutoryCheck

open MinimumLaw (Schedule Band figures phaseEnd)
open CheckFederalOrdinary (Owner)

-- Rev. Proc. 2024-40 §§2.11–2.12. The amended §55(d)(4)
-- first governs years *beginning* after 2025.
def table : Schedule → Band
  | .living .mfj | .living .qss => ⟨137000,1252700,4,239100⟩
  | .living .mfs => ⟨68500,626350,4,119550⟩
  | .estateTrust => ⟨30700,102500,4,239100⟩
  | _ => ⟨88100,626350,4,239100⟩

theorem indexed_limits (s : Schedule) : figures false s = table s := by
  cases s with
  | living f => cases f <;> decide +kernel
  | estateTrust => decide +kernel

def schedule : Owner → Schedule
  | .individual f _ => .living f
  | _ => .estateTrust

-- A negative starting amount is possible on Form 6251 line 1b.
-- The REMIC floor applies *after* §55(d)(2)'s MFS addition.
-- Keep income, exemptions and taxable excess in quarters of a dollar.
structure Exposure where
  separateIncrease4 : Nat
  amti4 : Int
  exemption4 : Nat
  taxableExcess4 : Nat
  deriving Repr, DecidableEq, ToJson

def exposure (s : Schedule) (esbtS : Bool) (raw : Int) (remic : Option Nat) : Exposure :=
  let b := figures false s
  let add := if s == .living .mfs then min (4*b.basic.toNat) (raw-phaseEnd b).toNat else 0
  let amount := 4*raw+add
  let floor := if let some n := remic then max amount (4*n) else amount
  let free := if esbtS then 0 else 4*b.basic.toNat - (floor-4*b.begins).toNat/4
  ⟨add,floor,free,floor.toNat-free⟩

-- In the only interval where the separate filer receives a
-- fractional dollar of additional income, the exemption is already
-- completely phased out. Thus division by four loses no exempt amount.
def statuteAdd (s : Schedule) (raw : Int) : Nat :=
  if s ≠ .living .mfs ∨ raw ≤ 900350 then 0
  else if raw ≥ 1174350 then 274000 else raw.toNat - 900350

def statutory (s : Schedule) (esbtS : Bool) (raw : Int) (remic : Option Nat) : Exposure :=
  let b := table s
  let a := statuteAdd s raw
  let m := max raw (remic.map Int.ofNat |>.getD raw)
  let amti := max (m*4) (raw*4 + (a:Int))
  let phase := if m ≤ b.begins then b.basic*4 else b.begins+b.basic*4-m
  let free := if esbtS then 0 else phase.toNat
  ⟨a,amti,free,(amti-free).toNat⟩

theorem separate_add_back (s : Schedule) (raw : Int) :
    (if s == .living .mfs then min (4*(table s).basic.toNat) (raw-phaseEnd (table s)).toNat else 0)
      = statuteAdd s raw := by
  by_cases h : s = .living .mfs
  · simp [h,table,phaseEnd,statuteAdd]; grind
  · simp [h,statuteAdd]

theorem exempt_exact (s : Schedule) (esbtS : Bool) (raw : Int) (remic : Option Nat) :
    exposure s esbtS raw remic = statutory s esbtS raw remic := by
  simp only [exposure,indexed_limits,separate_add_back,statutory]
  have hb : 0 ≤ (table s).basic := by
    cases s with
    | living f => cases f <;> decide
    | estateTrust => decide
  have ha : statuteAdd s raw = 0 ∨ (table s).begins + 4*(table s).basic ≤ raw := by
    by_cases h : s = .living .mfs <;> simp [h,statuteAdd,table]
    grind
  let a := statuteAdd s raw
  let m := max raw (remic.map Int.ofNat |>.getD raw)
  let amt := max (m*4) (raw*4+(a:Int))
  have hm : m ≥ raw := by unfold m; omega
  have hp : (if let some n := remic then max (4*raw+(a:Int)) (4*n) else 4*raw+(a:Int)) = amt := by
    cases remic <;> simp [m,amt] <;> omega
  have phase : 4*(table s).basic.toNat - (amt-4*(table s).begins).toNat/4 =
      (if m ≤ (table s).begins then (table s).basic*4 else
        (table s).begins + (table s).basic*4 - m).toNat := by
    change a = 0 ∨ _ at ha
    unfold amt
    split <;> omega
  change Exposure.mk a _ _ _ = ⟨a,amt,_,_⟩
  unfold a at hp
  rw [hp, phase]
  unfold m
  simp only [Exposure.mk.injEq, true_and]
  omega

theorem separate_addition_and_remic :
    exposure (.living .mfs) false 920350 none = ⟨20000,3701400,0,3701400⟩ ∧
    exposure (.living .mfs) false 920350 (some 930000) = ⟨20000,3720000,0,3720000⟩ ∧
    (exposure (.living .mfs) false 1174351 none).separateIncrease4 = 274000 ∧
    (exposure (.living .mfs) false 900349 none).exemption4 = 1 := by decide +kernel

theorem exemption_start_year :
    (exposure (.living .single) false 700000 none).exemption4 = 278750 ∧
    (figures true (.living .single)).step = 2 ∧ phaseEnd (figures true (.living .single)) < 700000 ∧
    (exposure .estateTrust true 30000 none).taxableExcess4 = 120000 ∧
    (exposure .estateTrust false 30000 none).taxableExcess4 = 0 := by decide +kernel

end TaxLaw.CheckFederalMinimumBasis
