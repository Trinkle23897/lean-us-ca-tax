import TaxLaw.StatutoryCheck
import TaxLaw.CleanEnergyCosts

namespace TaxLaw.CheckFederalEnergyCosts
open Lean StatutoryCheck

open California (Date)
open HouseholdCreditsLaw (ImprovementCosts HousingInterest)

structure Period where
  first : Date
  last : Date
  deriving Repr, ToJson, FromJson

def calendar : Period := ⟨⟨2025,1,1⟩,⟨2025,12,31⟩⟩

def Period.valid (p : Period) :=
  p.first.valid && p.last.valid && p.first.year == 2025 && p.last.year ≤ 2026 &&
    p.first.stamp ≤ p.last.stamp

def Period.includes (p : Period) (d : Date) := p.first.stamp ≤ d.stamp && d.stamp ≤ p.last.stamp

inductive Occupancy where
  | principal121 | residence | notUsedAsResidence
  deriving Repr, DecidableEq, ToJson, FromJson

structure Dwelling where
  inUS : Bool
  manufacturedHomeMeetsPart3280 : Option Bool
  use : Occupancy
  owned : Bool
  existing : Bool
  deriving Repr, ToJson, FromJson

def residential (h : Dwelling) :=
  h.inUS && h.manufacturedHomeMeetsPart3280 != some false && h.use != .notUsedAsResidence

def mainHome : Dwelling := ⟨true,none,.principal121,true,true⟩

-- Carry fractions through all intermediate calculations. Only the
-- result is serialized. The public program has no custom Rat instances.
structure Money where
  centsNumerator : Int
  denominator : Nat
  deriving Repr, DecidableEq, ToJson

def cash (a : Rat) : Money := ⟨a.num,a.den⟩
def cents (n : Nat) : Rat := n

def interestNumerator : HousingInterest → Nat
  | .direct => 1
  | .cooperative b n _ => if b then n else 0
  | .condominium a b c n _ => if a ∧ b ∧ c then n else 0

theorem share_of_building (q : HousingInterest) :
    q.ratio.1 = interestNumerator q := by
  cases q <;> simp [HousingInterest.ratio,interestNumerator,and_assoc]

def valid (q : ImprovementCosts) :=
  q.interest.supported && q.nonbusinessBps ≤ 10000 &&
    q.poolHotTubOrOtherFunction + q.priceAdjustmentsAndExcludedSubsidies ≤
      q.system + q.onsiteOriginal + q.connections

def expense (q : ImprovementCosts) : Rat := cents q.share.1 / cents q.share.2

def outlay (q : ImprovementCosts) : Rat :=
  let ordinary := q.system + q.onsiteOriginal + q.connections -
    (q.poolHotTubOrOtherFunction + q.priceAdjustmentsAndExcludedSubsidies)
  let portion := if 8000 ≤ q.nonbusinessBps then 10000 else q.nonbusinessBps
  cents (ordinary * portion * interestNumerator q.interest) / cents (10000 * q.interest.ratio.2)

theorem expenses_exact (q : ImprovementCosts) : expense q = outlay q := by
  have p := share_of_building q.interest
  simp only [expense,outlay,ImprovementCosts.share,ImprovementCosts.net]
  rcases k : q.interest.ratio with ⟨a,b⟩
  rw [k] at p
  simp only [Nat.sub_sub, ←p, Nat.mul_comm]
  grind

def amount (x : Nat) : ImprovementCosts := ⟨x,0,0,0,0,.direct,10000⟩

theorem eighty_percent_and_common_share :
    cash (expense {amount 310000 with nonbusinessBps := 7999}) = ⟨247969,1⟩ ∧
    cash (expense {amount 310000 with nonbusinessBps := 8000}) = ⟨310000,1⟩ ∧
    cash (expense {amount 310000 with interest := .condominium true true true 2 3}) =
      ⟨620000,3⟩ := by decide +kernel

end TaxLaw.CheckFederalEnergyCosts
