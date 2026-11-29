import TaxLaw.CredentialStudy
namespace TaxLaw.ExclusionLaw
open Lean
-- Relationships include the §152(f) adoption rule where
-- applicable. A different beneficiary must satisfy the rule for
-- this type of account.
inductive Relationship529
 | self | spouse | sibling152d2B | other152d2AtoG | spouseOf152d2AtoG | firstCousin | unrelated
 deriving DecidableEq, Repr, ToJson, FromJson
def kin529 (x : Relationship529) := x != .self && x != .unrelated
def kinPair (x : Relationship529) := (kin529 x, x == .sibling152d2B)
theorem family_and_siblings (x : Relationship529) (v : Bool × Bool) :
 some (kinPair x)=some v ↔
 (v.1=true ↔ x∈[.spouse,.sibling152d2B,.other152d2AtoG,.spouseOf152d2AtoG,.firstCousin]) ∧
 (v.2=true ↔ x=.sibling152d2B) := by
 cases v;cases x <;> simp [kinPair,kin529] <;> grind

inductive Destination
 | another529 | eligibleABLE (otherAnnualContributions base529Ab2Bi : Nat)
 deriving Repr,ToJson,FromJson
structure Rollover where
 to : Destination
 recipient : Relationship529
 daysAfter : Nat
 amountTransferred : Nat
 sameBeneficiaryPriorTransferWithin12Months : Bool
 deriving Repr,ToJson,FromJson
-- For the 2025 window. An ABLE rollover uses only the base
-- allowance, not the additional employee contribution allowance.
def transferred (x : Rollover) : Nat :=
 if x.daysAfter>60 || x.recipient == .unrelated then 0 else
 match x.to with
 | .another529 =>
    if x.recipient == .self && x.sameBeneficiaryPriorTransferWithin12Months then 0 else x.amountTransferred
 | .eligibleABLE paid limit => min x.amountTransferred (limit-paid)
theorem account_or_able (x : Rollover) (v : Nat) :
 some (transferred x)=some v ↔
 if x.daysAfter≤60 ∧ (x.recipient=.self ∨ kin529 x.recipient) then match x.to with
 | .another529 => v=(if x.recipient=.self ∧ x.sameBeneficiaryPriorTransferWithin12Months
                             then 0 else x.amountTransferred)
 | .eligibleABLE paid limit => v=min (limit-paid) x.amountTransferred
 else v=0 := by
 cases h : x.to <;> simp [transferred,kin529,h,Nat.min_comm] <;> grind

-- Change of *different* designated beneficiary, with tax
-- consequences for transfers to a lower generation.
def changeFamily (kinAndSameOrHigherGeneration : Relationship529 × Bool) :=
 let (k,higher):=kinAndSameOrHigherGeneration
 if k == Relationship529.self then none else some (kin529 k, !(kin529 k && higher))
theorem different_taxes (x : Relationship529 × Bool) (v : Bool × Bool) :
 changeFamily x=some v ↔ x.1≠.self ∧
 (v.1=true ↔ x.1≠.unrelated) ∧
 (v.2=true ↔ x.1=.unrelated ∨ ¬x.2) := by
 cases x;rcases v with ⟨a,b⟩;simp [changeFamily,kin529,sameAnswer a,sameAnswer b];grind

structure Refund529 where
 refundFromSchoolForEligibleCost : Nat
 distributedForYear : Nat
 replacedInQualifiedProgramSameBeneficiary : Nat
 daysSinceRefund : Nat
 deriving Repr,ToJson,FromJson
def restoredAmount (x : Refund529) :=
 if x.daysSinceRefund>60 then 0 else
 min x.distributedForYear (min x.refundFromSchoolForEligibleCost x.replacedInQualifiedProgramSameBeneficiary)
theorem replace_tuition (x : Refund529) (v : Nat) :
 some (restoredAmount x)=some v ↔ (if x.daysSinceRefund≤60 then
   v=min (min x.distributedForYear x.replacedInQualifiedProgramSameBeneficiary) x.refundFromSchoolForEligibleCost
   else v=0) := by simp [restoredAmount];grind

-- Ordinary §529 and ABLE contributions and distributions.
-- Neither a generation change nor a new recipient is ordinary.
inductive TransferEvent
 | contributionForDesignated | distributionToDesignated
 | ordinaryInterestAtDeath | distributionOnDeathOfBeneficiary
 deriving Repr,DecidableEq,ToJson,FromJson
inductive TransferStatus
 | completedPresentGiftOutside2503e | noTaxableGift | noInclusionMerelyForInterest
 | estateSafeHarborUnavailable
 deriving Repr,DecidableEq,ToJson
def propertyTaxes (able : Bool) : TransferEvent → Option TransferStatus
 | .contributionForDesignated => some .completedPresentGiftOutside2503e
 | .distributionToDesignated => some .noTaxableGift
 | .ordinaryInterestAtDeath => if able then none else some .noInclusionMerelyForInterest
 | .distributionOnDeathOfBeneficiary => if able then none else some .estateSafeHarborUnavailable
theorem gift_or_estate (able : Bool) (x : TransferEvent) (v : TransferStatus) :
 propertyTaxes able x=some v ↔ match v with
 | .completedPresentGiftOutside2503e => x=.contributionForDesignated
 | .noTaxableGift => x=.distributionToDesignated
 | .noInclusionMerelyForInterest => able=false ∧ x=.ordinaryInterestAtDeath
 | .estateSafeHarborUnavailable => able=false ∧ x=.distributionOnDeathOfBeneficiary := by
 cases able <;> cases x <;> cases v <;> simp [propertyTaxes]
end TaxLaw.ExclusionLaw
