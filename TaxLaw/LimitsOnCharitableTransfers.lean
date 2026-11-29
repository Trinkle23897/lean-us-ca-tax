import TaxLaw.DonorProofAndFinalJudgment
namespace TaxLaw.AnnualTaxLaw
open Lean
open Charity
def contributionClass (ca : Bool) (p : Bool × Gift) := rowFor ca p.1 p.2

def ClassForYear (ca : Bool) (p : Bool × Gift) (l : Charity.Limit) : Prop :=
  let g := p.2
  let ordinary := ¬g.forUse ∧ g.group≠.other ∧ g.group≠.otherPrivateFoundation ∧
    (ca → g.group≠.agriculturalResearchOnly)
  let gain := appreciated ca g.date g.item
  match g.item with
  | .conservation _ _ _ farmer =>
      Rules.Clauses (¬ca) farmer .capital30 .conservation50 .conservation100 l
  | _ =>
     (¬ordinary → l=if gain then .capital20 else .other30) ∧
     (ordinary → l=if isMoney g.item && !ca then .cash60 else
         if gain && !p.1 then .capital30 else .public50)

theorem which_limit_in_2025 (ca : Bool) (p : Bool × Gift) (l : Charity.Limit) :
    some (contributionClass ca p)=some l ↔ ClassForYear ca p l := by
  have m := show major ca p.2.forUse p.2.group ↔
    ¬p.2.forUse ∧ p.2.group≠.other ∧ p.2.group≠.otherPrivateFoundation ∧
    (ca → p.2.group≠.agriculturalResearchOnly) by simp [major];grind
  simp only [ClassForYear,←m]
  cases a : p.2.item <;> simp [contributionClass,rowFor,a,Rules.Clauses] <;> grind

/-- This termination applies only under the January 1, 2015
    text that California expressly reuses. -/
def endsBeforeGift (taxYearStarts : Nat) := decide (taxYearStarts>20141231)

theorem ending_both_enhanced_limits (s : Nat) (r : Bool) :
    some (endsBeforeGift s)=some r ↔ (r=false ↔ s≤20141231) := by
  cases r <;> simp [endsBeforeGift]

structure CompanyLimit where
  modifiedBase : Int
  ordinary : Nat
  conservation : Nat
  qualifiedConservation : Bool
  nonpublicQualifiedFarmerAndRestrictedProduction : Bool
  approvedNativeCorporation : Bool
  deriving Repr,ToJson,FromJson

def companyGift (ca : Bool) (p : CompanyLimit) :=
  corporationGiftLimit ca p.qualifiedConservation p.nonpublicQualifiedFarmerAndRestrictedProduction
      p.approvedNativeCorporation p.modifiedBase p.ordinary p.conservation

theorem special_room_from_remaining_base (ca : Bool) (p : CompanyLimit) (r : Nat × Nat) :
    some (companyGift ca p)=some r ↔
     let base := p.modifiedBase.toNat
     let special := ¬ca ∧ p.qualifiedConservation ∧
         (p.nonpublicQualifiedFarmerAndRestrictedProduction ∨ p.approvedNativeCorporation)
     (special → r.1=min p.ordinary (pct base 1) ∧ r.2=min p.conservation (base-r.1)) ∧
     (¬special → r.1=min (p.ordinary+p.conservation) (pct base 1) ∧ r.2=0) := by
  obtain ⟨a,b⟩:=r
  simp [companyGift,corporationGiftLimit,specialCorporate,corporateRoom];grind

def publicGift : Bool × Gift := (false,sampleGift 1 (.cash 55000))
def nonpublicFarm : CompanyLimit := ⟨200000,12000,100000,true,true,false⟩
end TaxLaw.AnnualTaxLaw
