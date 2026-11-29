import TaxLaw.RentConditions
import TaxLaw.ZoneWages
namespace TaxLaw.Conditional
open Lean
open Quoted Elections Markets
set_option maxRecDepth 20000

structure LandUse where
  inZone : Bool
  outZone : Bool
  insideSubstantialRelativeToOutside : Bool
  connects : Bool
  deriving Repr, ToJson, FromJson

-- §1397C(f) treats only activities, services, and assets on
-- these parcels as situated inside. It does not deem an
-- employee's home to be in the zone.
def extendedSite (l : LandUse) :=
  l.inZone && l.outZone && l.insideSubstantialRelativeToOutside && l.connects

def sited (l : LandUse) (inside onOutsideParcel : Bool) :=
  inside || (onOutsideParcel && extendedSite l)

theorem contiguous_uses (l : LandUse) (q : Bool) :
    sited l true q ∧
    (sited l false q ↔ q ∧ l.inZone ∧ l.outZone ∧
      l.insideSubstantialRelativeToOutside ∧ l.connects) := by
  simp [sited,extendedSite,and_assoc]

inductive BusinessUse where
  | ordinary
  -- Nonoverlapping verified amounts. Equipment uses the
  -- established measure of rentals, not automatically dollars.
  | equipment (businesses residentsOutsideFirst other : Nat)
  | building (residential168 : Bool) (established certifiedOnly otherIncome : Nat)
  deriving Repr, ToJson, FromJson

def rentalTest : BusinessUse → Bool
  | .ordinary => true
  | .equipment b r o => b+r+o > 0 && o ≤ b+r
  | .building home b cert o => !home && b+cert+o > 0 && o ≤ b+cert

theorem tangible_half (b r o : Nat) (pos : 0 < b+r+o) :
    interpret (.implication zoneHalf) (some true) (given (decide (2*(b+r) ≥ b+r+o))) =
      determined (rentalTest (.equipment b r o)) ∧
    (rentalTest (.equipment b r o) ↔ 2*(b+r) ≥ b+r+o) := by
  have e : decide (2*(b+r) ≥ b+r+o) = rentalTest (.equipment b r o) := by
    simp [rentalTest,pos]; omega
  rw [e]
  refine ⟨consequences zoneHalf (by decide) _,?_⟩
  simp [rentalTest,pos]; omega

theorem certifications (home : Bool) (b c n : Nat) (pos : b+c+n > 0) :
    rentalTest (.building home b c n) ↔ home = false ∧ 2*(b+c) ≥ b+c+n := by
  simp [rentalTest,pos]; grind

structure Sector where
  kind : BusinessUse
  predominantlyIntangiblesForSaleOrLicense : Bool
  facility144c6B : Bool
  principalFarmingAggregated : Option FarmAssets
  deriving Repr, ToJson, FromJson

def eligibleTrade (s : Sector) :=
  rentalTest s.kind && !s.predominantlyIntangiblesForSaleOrLicense &&
    !s.facility144c6B && !s.principalFarmingAggregated.any largeFarm

theorem sector_exclusions (s : Sector) :
    eligibleTrade s ↔ rentalTest s.kind ∧
      !s.predominantlyIntangiblesForSaleOrLicense ∧ !s.facility144c6B ∧
      (∀ a, s.principalFarmingAggregated = some a → max a.unadjusted a.fairMarket + a.leased ≤ 500000) := by
  cases h : s.principalFarmingAggregated <;> simp [eligibleTrade,h,largeFarm,and_assoc]

-- 'otherSpecified' covers the listed securities and contracts
-- and similar property designated by regulation. Separate out
-- cash and equivalents held as reasonable working capital.
inductive Financial where
  | workingCash
  | debt (months : Nat) (working receivable1221a4 : Bool)
  | otherSpecified
  deriving Repr, ToJson, FromJson

def nonqualified : Financial → Bool
  | .workingCash => false
  | .debt m w r => !r && (!w || m > 18)
  | .otherSpecified => true

theorem financial_exception (m : Nat) (w r : Bool) :
    (nonqualified (.debt m w r) = false ↔ r ∨ (w ∧ m ≤ 18)) ∧
    nonqualified .otherSpecified ∧ nonqualified .workingCash = false := by
  simp [nonqualified]; grind
end TaxLaw.Conditional
