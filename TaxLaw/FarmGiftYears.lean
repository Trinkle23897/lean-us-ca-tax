import TaxLaw.RedemptionAttribution
import TaxLaw.GivingRules
namespace TaxLaw.Sections
open Lean
open Charity
/-- The version on January 1, 2015, retained §170(b)(2)(B)(iii).
    Date substitution is for the land-use condition, not the sunset.
    The two attributes describe only these RTC §24358(b) tests. -/
def farmDates (start gift : Nat) := (decide (start ≤ 20141231),decide (gift ≥ 20100101))
def modifiesBase (s23802e s24357through9 article2chap7 s24407through9 : Bool) :=
  s23802e || s24357through9 || (article2chap7 && !s24407through9)
def ignoreNetChange (number : Nat) (subdivisionE article2 : Bool) :=
  modifiesBase (number == 23802 && subdivisionE) (24357 ≤ number && number ≤ 24359)
    article2 (24407 ≤ number && number ≤ 24409)
theorem income_without (i : Nat) (letter : Bool) :
    (24407 ≤ i ∧ i ≤ 24409 → ¬ignoreNetChange i letter true) ∧
    (ignoreNetChange 23802 letter false ↔ letter) ∧
    (24357 ≤ i → i ≤ 24359 → ignoreNetChange i letter false) := by
  simp [ignoreNetChange,modifiesBase];grind

def caFarm (start gift : Nat) (qcc farmerRestricted : Bool) :=
   qcc && farmerRestricted && (farmDates start gift).1

theorem frozen_termination (start gift : Nat) (after : 20141231 < start) (q f n : Bool) :
    caFarm start gift q f = specialCorporate true q f n ∧
    (specialCorporate false q f n ↔ q ∧ (f ∨ n)) ∧
    ((farmDates start gift).2 ↔ 20100101 ≤ gift) := by
  simp [caFarm,farmDates,specialCorporate,show ¬start ≤ 20141231 by omega]

def caLandDonee (either24359ab s23701d s509a2 s509a3 controlledByQualified : Bool) :=
  either24359ab || (s23701d && (s509a2 || (s509a3 && controlledByQualified)))

theorem controlled_support (control : Bool) :
    (caLandDonee false true false true control ↔ control) ∧
    ¬caLandDonee false false true true control := by simp [caLandDonee]

-- Basis allocation to the donated easement uses the ratio of
-- the right's value to the entire tract before the grant.
-- Here require exact whole dollars. No adjacent-property gain.
def dividedBasis (total gift before : Nat) : Option Nat :=
  if 0 < before && gift ≤ before && total*gift % before == 0
    then some (total*gift/before) else none
theorem allocate_right (total gift before part : Nat) (k : dividedBasis total gift before = some part) :
    part*before = total*gift ∧ part+(total-part) = total := by
  simp [dividedBasis] at k
  have eqn := Nat.mod_add_div (total*gift) before
  have eq : part*before = total*gift := by rw [k.1.2,k.2,Nat.zero_add,Nat.mul_comm before] at eqn; exact eqn
  have le : part*before ≤ total*before := eq ▸ Nat.mul_le_mul_left total k.1.1.2
  have bound : part ≤ total := Nat.le_of_mul_le_mul_right le k.1.1.1
  exact ⟨eq,by omega⟩
end TaxLaw.Sections
