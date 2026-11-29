import TaxLaw.TradeOwnership
namespace TaxLaw.TradeParts
open Lean
open TaxCode.Individual

-- Income before §68 and §199A. Do not let either the general
-- deduction or the cooperative deduction set its own cap.
def beforeBoth (agi allowedWithout68 : Int) := agi-allowedWithout68
def withLimitation (agi allowedWithout68 : Int) (limited68 a g : Nat) :=
  beforeBoth agi allowedWithout68 + limited68 - a - g

theorem order_of_caps (agi allowances : Int) (limited68 a g : Nat) :
    let v := withLimitation agi allowances limited68 a g
    v + a + g - limited68 = beforeBoth agi allowances ∧
      (v + g - limited68).toNat = (beforeBoth agi allowances).toNat - a := by
  simp only [withLimitation]; omega

theorem minimum_income (x : Personal.Input) (p : Personal.Prepared) (i : Bool) (diff : Int) :
    let y := {x with otherFederalAMTI := x.otherFederalAMTI+diff}
    (Personal.federal y p i).audit.qualifiedBusinesses? = (Personal.federal x p i).audit.qualifiedBusinesses? ∧
    (Personal.federal y p i).line.qbiDeduction = (Personal.federal x p i).line.qbiDeduction := ⟨rfl,rfl⟩

-- §199A(f)(3). Income deduction under chapter 1 has no place in
-- the bases for chapters 2 (SE) or 2A (NIIT).
theorem chapter_limit (x : Personal.Input) (p : Personal.Prepared) (i : Bool) (d : QBI.Account) :
    let y := QBI.withBook x (some d)
    let a := (Personal.federal x p i).line
    let b := (Personal.federal y p i).line
    a.seTax = b.seTax ∧ a.niit = b.niit ∧ a.additionalMedicare = b.additionalMedicare :=
  ⟨rfl,rfl,rfl⟩

-- §199A(i)(3). Index levels are chained CPI-U averages under
-- §1(f)(3)-(6), in common units. No future index is supplied.
def adjustedFive (anchor chained2025 previous : Nat) :=
  anchor + 5*((2*anchor*(previous-chained2025)+5*chained2025)/(10*chained2025))
def ifAfter (firstYear chained2025 previous : Nat) : Option (Nat × Nat) :=
  if firstYear < 2026 then none
  else if firstYear = 2026 then some (400,1000)
  else if chained2025 = 0 || previous = 0 then none
  else some (adjustedFive 400 chained2025 previous,adjustedFive 1000 chained2025 previous)

theorem separate_index (y n earlier later : Nat) :
    (y < 2026 → ifAfter y earlier later = none) ∧
    ifAfter 2026 earlier later = some (400,1000) ∧
    n ≤ adjustedFive n earlier later ∧ (adjustedFive n earlier later - n) % 5 = 0 ∧
    (earlier > 0 → later ≤ earlier → adjustedFive n earlier later = n) := by
  refine ⟨by intro h; simp [ifAfter,h],rfl,?_,?_,?_⟩
  · simp [adjustedFive]
  · simp [adjustedFive]
  · intro h l
    simp [adjustedFive,show later-earlier=0 by omega,
      Nat.div_eq_of_lt (show 5*earlier < 10*earlier by omega)]

-- Rules the Secretary is directed to supply. Distinguish a duty
-- to regulate from a taxpayer's independently calculable amount.
inductive Delegation where
  | periodAndTransfers | allocationRestrictionsAndReporting | tieredEntities
  | productionCostAllocation | cooperativeAntiDuplicationFromFormer199
  | propertyLifeSafeguardSimilar179 | ubia1031and1033
  deriving DecidableEq

def rulemaking : Nat → List Delegation
  | 28 => [.periodAndTransfers]
  | 96 => [.allocationRestrictionsAndReporting,.tieredEntities]
  | 123 => [.productionCostAllocation]
  | 148 => [.cooperativeAntiDuplicationFromFormer199]
  | 149 => [.propertyLifeSafeguardSimilar179,.ubia1031and1033]
  | _ => []

theorem distinct_duties (d : Delegation) :
    ∃ pos, d ∈ rulemaking pos ∧
      ∀ other, d ∈ rulemaking other → pos = other := by
  cases d <;>
    first | refine ⟨28,by decide,?_⟩ | refine ⟨96,by decide,?_⟩
          | refine ⟨123,by decide,?_⟩ | refine ⟨148,by decide,?_⟩ | refine ⟨149,by decide,?_⟩
  all_goals intro i h; unfold rulemaking at h; split at h <;> simp_all
end TaxLaw.TradeParts
