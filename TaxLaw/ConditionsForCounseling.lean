import TaxLaw.RevokedDesignations
namespace TaxLaw.EntityIncomeLaw
open Lean

inductive RelatedHolding where
  | corporateVote | partnershipProfit | trustBeneficial | estateBeneficial
  deriving Repr,ToJson,FromJson,DecidableEq

structure CreditStake where
   kind : RelatedHolding
   percentageBP : Nat
   carriesOnListedFinancialServices : Bool
   exemptCharityHere : Bool
   deriving Repr,ToJson,FromJson

def stakePermitted (s : CreditStake) :=
   !s.carriesOnListedFinancialServices || (s.exemptCharityHere && s.kind != .estateBeneficial) ||
       s.percentageBP≤3500

structure CreditPractice where
   tailored : Bool
   loansWithInterestOrFees : Bool
   negotiatesLoans : Bool
   creditRepairMoreThanIncidental : Bool
   chargesSeparatelyForCreditRepair : Bool
   refusesForInabilityToPayOrIneligibilityOrRefusalOfDebtPlan : Bool
   reasonableFeesWaivableForInability : Bool
   chargesImpermissiblePercentageOfDebtPaymentsOrSavings : Bool
   broadPublicControlThroughout : Bool
   maxInsiderVotesExcludingIndependentDebtBP : Nat
   maxInsiderVotesIncludingIndependentDebtBP : Nat
   interests : List CreditStake
   receivedForPlanReferralsOrPaidForConsumerReferrals : Bool
   deriving Repr,ToJson,FromJson

def practicesAllowed (p : CreditPractice) :=
   p.tailored && !p.loansWithInterestOrFees && !p.negotiatesLoans &&
     !p.creditRepairMoreThanIncidental && !p.chargesSeparatelyForCreditRepair &&
     !p.refusesForInabilityToPayOrIneligibilityOrRefusalOfDebtPlan && p.reasonableFeesWaivableForInability &&
     !p.chargesImpermissiblePercentageOfDebtPaymentsOrSavings && p.broadPublicControlThroughout &&
     p.maxInsiderVotesExcludingIndependentDebtBP≤2000 && p.maxInsiderVotesIncludingIndependentDebtBP≤4900 &&
     p.interests.all stakePermitted && !p.receivedForPlanReferralsOrPaidForConsumerReferrals

structure ConsumerAdvice where
   publicEducationOrCounselingSubstantialPurpose : Bool
   practice : CreditPractice
   charity3orSocial4 : Nat
   solicitsDuringInitialCounselingOrService : Bool
   creditorRevenueFromPlanServices : Nat
   totalRevenue : Nat
   exemptCharityWithSubstantialPurposeOnFederalEnactmentOrJan2009CA : Bool
   ordinalYearAfterFederalOrStateStart : Nat
   noticeOfApplicationForCounselingRecognition : Bool
   deriving Repr,ToJson,FromJson

/-- State substitute dates in §23703.7(e) and (f) concern, respectively,
    initial eligibility and the starting point for the grandfathered
    year count. Only years one, two and three have increased caps. -/
def counselingRate (q : ConsumerAdvice) :=
   let n := q.ordinalYearAfterFederalOrStateStart
   if q.exemptCharityWithSubstantialPurposeOnFederalEnactmentOrJan2009CA && 0<n && n≤3
        then 90-10*n else 50

def categoryExtra (x : ConsumerAdvice) :=
   if x.charity3orSocial4==3 then !x.solicitsDuringInitialCounselingOrService &&
      100*x.creditorRevenueFromPlanServices≤counselingRate x*x.totalRevenue
   else x.charity3orSocial4==4 && x.noticeOfApplicationForCounselingRecognition

def adviceDisqualifies (q : ConsumerAdvice) :=
   q.publicEducationOrCounselingSubstantialPurpose && !(practicesAllowed q.practice && categoryExtra q)

theorem credit_counsel_rule (x : ConsumerAdvice) (v : Bool) :
    some (adviceDisqualifies x)=some v ↔
    (v ↔ x.publicEducationOrCounselingSubstantialPurpose ∧
     ¬(practicesAllowed x.practice ∧
        ((x.charity3orSocial4=3 ∧ ¬x.solicitsDuringInitialCounselingOrService ∧
          100*x.creditorRevenueFromPlanServices≤counselingRate x*x.totalRevenue) ∨
         (x.charity3orSocial4=4 ∧ x.noticeOfApplicationForCounselingRecognition)))) := by
   cases v <;> simp [adviceDisqualifies,categoryExtra] <;> grind

theorem transition_rates (x : ConsumerAdvice) :
   counselingRate x =
     if !x.exemptCharityWithSubstantialPurposeOnFederalEnactmentOrJan2009CA then 50 else
      match x.ordinalYearAfterFederalOrStateStart with
       | 1 => 80 | 2 => 70 | 3 => 60 | _ => 50 := by
    simp [counselingRate];grind

theorem vote_and_business_limits (x : CreditPractice) (h : practicesAllowed x) :
    x.maxInsiderVotesExcludingIndependentDebtBP≤2000 ∧ x.maxInsiderVotesIncludingIndependentDebtBP≤4900 ∧
      ∀ s∈x.interests, s.carriesOnListedFinancialServices → (¬s.exemptCharityHere ∨ s.kind = .estateBeneficial) →
         s.percentageBP≤3500 := by
    simp [practicesAllowed,List.all_eq_true,stakePermitted] at h;grind

def creditReceipts (creditors : Nat) : ConsumerAdvice :=
   let p : CreditPractice := ⟨true,false,false,false,false,false,true,false,true,2000,4900,
      [⟨.partnershipProfit,3500,true,false⟩],false⟩
   ⟨true,p,3,false,creditors,300000,false,16,false⟩
end TaxLaw.EntityIncomeLaw
