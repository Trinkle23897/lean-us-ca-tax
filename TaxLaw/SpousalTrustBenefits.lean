import TaxLaw.TrustSupportOutOfCorpus
namespace TaxLaw.FiduciaryLaw
open Lean
/-- Exercise is by grantor, nonadverse party, or both.
    Distributions include amounts held for later benefit. -/
structure BenefitPower where
  effectiveByGrantorOrNonadverse : Bool
  needsAdverseApproval : Bool
  distributeToEitherSpouse : Bool
  accumulateToEitherSpouse : Bool
  premiumsOnEitherLife : Bool
  policyIrrevocablyFor170c : Bool
  onlyAfterEvent : Bool
  eventWouldRevert673 : Bool
  eventOccurred : Bool
  released : Bool
  deriving Repr, ToJson, FromJson

def delayedBenefit (s : BenefitPower) : FuturePower :=
  ⟨s.effectiveByGrantorOrNonadverse && !s.needsAdverseApproval &&
      (s.distributeToEitherSpouse || s.accumulateToEitherSpouse ||
       (s.premiumsOnEitherLife && !s.policyIrrevocablyFor170c)),
    s.onlyAfterEvent,s.eventWouldRevert673,s.eventOccurred,s.released⟩

def incomeEnjoyed (s : BenefitPower) := exercisableNow (delayedBenefit s)

theorem irrevocable_charity_exception (s : BenefitPower) (v : Bool) :
    some (incomeEnjoyed s)=some v ↔
    (v ↔ s.effectiveByGrantorOrNonadverse ∧ ¬s.needsAdverseApproval ∧ ¬s.released ∧
      (s.distributeToEitherSpouse ∨ s.accumulateToEitherSpouse ∨
        (s.premiumsOnEitherLife ∧ ¬s.policyIrrevocablyFor170c)) ∧
      (s.eventOccurred ∨ ¬s.onlyAfterEvent ∨ s.eventWouldRevert673)) := by
  unfold incomeEnjoyed
  rw [adverse_timing]
  simp only [delayedBenefit,Bool.and_eq_true,Bool.or_eq_true]
  grind

def spouseInsurance (charity : Bool) : BenefitPower :=
  ⟨true,false,false,false,true,charity,false,false,false,false⟩

theorem payment_purpose_matters :
  incomeEnjoyed (spouseInsurance true)=false ∧
  incomeEnjoyed (spouseInsurance false)=true := by decide +kernel
end TaxLaw.FiduciaryLaw
