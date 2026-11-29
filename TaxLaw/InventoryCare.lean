import TaxLaw.Withdrawals
namespace TaxLaw.Sections
open Lean
-- §170(e)(3)(A), (B). Qualifying organization and property
-- classifications are established independently of income limits.
structure Care where
  exempt501c3 : Bool
  privateNonoperating509 : Bool
  relatedUse : Bool
  solelyIllNeedyOrInfants : Bool
  exchangesForValue : Bool
  writtenBothUses : Bool
  regulated : Bool
  compliesAtGift : Bool
  compliantPriorDays : Nat
  deriving Repr,ToJson,FromJson

def satisfiesFDCA (c : Care) :=
  !c.regulated || (c.compliesAtGift && c.compliantPriorDays ≥ 180)
def assurances (c : Care) := c.relatedUse && c.solelyIllNeedyOrInfants &&
    !c.exchangesForValue && c.writtenBothUses && satisfiesFDCA c
def enhancement170 (c : Care) (property1221a1or2 cCorp : Bool) :=
  property1221a1or2 && cCorp && c.exempt501c3 && !c.privateNonoperating509 && assurances c
theorem four_requirements (c : Care) (asset company : Bool) :
    Lists.read (.logic .allOf) [121,122,123,124]
      (OrdinaryBase.evidenceFor [(121,c.relatedUse && c.solelyIllNeedyOrInfants),
        (122,!c.exchangesForValue),(123,c.writtenBothUses),(124,satisfiesFDCA c)]) =
        .resolved (.test (.condition (assurances c))) ∧
    (enhancement170 c asset company ↔ asset ∧ company ∧ c.exempt501c3 ∧
      ¬ c.privateNonoperating509 ∧ c.relatedUse ∧ c.solelyIllNeedyOrInfants ∧
      ¬ c.exchangesForValue ∧ c.writtenBothUses ∧
      (c.regulated → c.compliesAtGift ∧ c.compliantPriorDays ≥ 180)) := by
  constructor
  · evaluate_group; simp [assurances,Bool.and_assoc]
  · simp [enhancement170,assurances,satisfiesFDCA]; grind

-- Both entries are measured in half dollars. §170(e)(3)(B)
-- reduces the *reduction* otherwise required for ordinary gain.
def secondReduction (v b : Nat) := (2*v-(v-b))-4*b
theorem gain_reduction (v b : Nat) :
    Lists.read (.quantity .sum) [126,127]
      (Lists.pair 126 127 (↑(v-b) : Int) (secondReduction v b)) =
        .resolved (.amount ⟨(↑(v-b+secondReduction v b) : Int),1⟩) ∧
    2*v-((v-b)+secondReduction v b) = Charity.enhancedTwice v b ∧
    Charity.enhancedTwice v b ≥ 2*Charity.stateCorporationProperty v b := by
  constructor
  · simp [Lists.read,Lists.select,Lists.amount,Lists.pair,Lists.Values.positions,Lists.Operator.arityOk]
  · simp only [secondReduction,Charity.enhancedTwice,Charity.stateCorporationProperty];omega
end TaxLaw.Sections
