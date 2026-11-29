import TaxLaw.ListedTaxes
import TaxLaw.Transfers
namespace TaxLaw.Lists
open Lean
open Realty
open California (Date)
def familyAddition (t : Date) (b m : Nat) :=
  if m < b + familyLimit t then 0 else m - (b + familyLimit t)

theorem family_value (t : Date) (old market : Nat) (valid : t.valid2025) :
    let bonus := familyAddition t old market
    read (.quantity .sum) [12,13] (pair 12 13 old bonus) = .resolved (.amount ⟨(old+bonus:Nat),1⟩) ∧
    California.Property.intergenerational t old market = some (old+bonus) ∧
    (bonus > 0 ↔ market > old+familyLimit t) := by
  refine ⟨add_pair ..,?_,?_⟩
  · rw [family_base t valid]
    congr 1
    unfold familyAddition; split <;> omega
  · unfold familyAddition; split <;> omega

-- Each condition refers to the same parcel, transfer and Governor's
-- declaration. No extension of the separate occupancy requirement.
def fireTests (t : Date) (x : FireRelief) : Evidence :=
  ⟨some true,.checks [(38,some (x.incident != .other && x.reassessedUnder170)),
    (39,some (x.unrecordedChange && x.emergency.stamp ≤ x.assessmentIssued.stamp)),
    (40,some (decide (x.emergency.stamp ≤ t.stamp)))]⟩

theorem three_requirements (a b c : Bool) :
    read (.logic .allOf) [38,39,40] ⟨some true,.checks [(38,some a),(39,some b),(40,some c)]⟩ =
      .resolved (.test (.condition true)) ↔ a ∧ b ∧ c := by
  cases a <;> cases b <;> cases c <;> decide +kernel

theorem fire_conditions (t : Date) (x : FireRelief) :
    fireConditions t x = true ↔ 20260101 ≤ x.determination.stamp ∧
      read (.logic .allOf) [38,39,40] (fireTests t x) = .resolved (.test (.condition true)) := by
  simp [fireConditions, fireTests,three_requirements,and_assoc]

theorem filing_after_fire (t : Date) (c : Realty.Claim) (x : FireRelief) (m : Nat) (day : Date)
    (fire : c.wildfire = some x) :
    extension t c m day ↔
      read (.logic .allOf) [38,39,40] (fireTests t x) = .resolved (.test (.condition true)) ∧
      20260101 ≤ x.determination.stamp ∧ c.claimDate.stamp < 20310101 ∧ day.stamp < 20310101 ∧
        ∃ notice, c.mailedSupplementalOrEscape = some notice ∧ ISO.within notice m day := by
  cases h : c.mailedSupplementalOrEscape <;> simp [extension,h,fire,fire_conditions,and_assoc]; grind
end TaxLaw.Lists
