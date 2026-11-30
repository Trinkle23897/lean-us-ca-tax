import TaxLaw.EligibilityOfBenefitPlans
namespace TaxLaw.EntityIncomeLaw
open Lean
inductive PlanCategory where
  | charity | supplementalTrust | other
  deriving Repr,ToJson,FromJson,DecidableEq

structure UnderReview where
    category : PlanCategory
    religious : Bool
    trust : Bool
    regularFacultyCurriculumAndEnrolledAttendance : Bool
    usualSubstantialPublicOrGovSupportExcludingExemptFunctionReceipts : Bool
    operatedSupervisedControlledOrPrincipallySupportedByExcludedReligiousNontrust : Bool
    principalMedicalHospitalCareEducationOrResearch : Bool
    deriving Repr,ToJson,FromJson

def excludedOrganization (u : UnderReview) :=
    (u.religious && !u.trust) || u.regularFacultyCurriculumAndEnrolledAttendance ||
    u.usualSubstantialPublicOrGovSupportExcludingExemptFunctionReceipts ||
    u.operatedSupervisedControlledOrPrincipallySupportedByExcludedReligiousNontrust ||
    u.principalMedicalHospitalCareEducationOrResearch

def subjectPlan (q : UnderReview) := q.category != .other && !excludedOrganization q

theorem who_is_examined (u : UnderReview) (b : Bool) :
    some (subjectPlan u)=some b ↔
     (b ↔ (u.category = .charity ∨ u.category = .supplementalTrust) ∧
      (u.religious → u.trust) ∧ ¬u.regularFacultyCurriculumAndEnrolledAttendance ∧
       ¬u.usualSubstantialPublicOrGovSupportExcludingExemptFunctionReceipts ∧
       ¬u.operatedSupervisedControlledOrPrincipallySupportedByExcludedReligiousNontrust ∧
       ¬u.principalMedicalHospitalCareEducationOrResearch) := by
    cases h : u.category <;> simp [subjectPlan,excludedOrganization,h] <;> grind

structure Proposed where
   organization : UnderReview
   counterparty : TaxExempt.Related
   activity : TaxExempt.Action
   deriving Repr,ToJson,FromJson

def isSupplemental (s : Proposed) := s.organization.category == .supplementalTrust

def prohibited (s : Proposed) :=
   subjectPlan s.organization && TaxExempt.related s.counterparty &&
       TaxExempt.suspectWith (isSupplemental s) (isSupplemental s) s.activity

def suspectInvestment (trust : Bool) : TaxExempt.Action → Prop
   | .lend interest secured note employer =>
        ¬interest ∨ (¬secured ∧ (trust →
          ¬note.any TaxExempt.deemedSecurity ∧ ¬employer.any TaxExempt.employerException))
   | .pay paid value | .substantialPurchase paid value => paid>value
   | .substantialSale price value => price<value
   | .preferentialService => True
   | .diversion substantial => substantial

theorem dealings_with_insiders (s : Proposed) (v : Bool) :
   some (prohibited s)=some v ↔ (v ↔ subjectPlan s.organization ∧
       TaxExempt.related s.counterparty ∧ suspectInvestment (isSupplemental s) s.activity) := by
   have y : TaxExempt.suspectWith (isSupplemental s) (isSupplemental s) s.activity ↔
         suspectInvestment (isSupplemental s) s.activity := by
      cases s.activity <;> simp [TaxExempt.suspectWith,suspectInvestment]; grind
   rw [←y]; simp [prohibited];grind

theorem limits_on_bonds (n : TaxExempt.Note) :
  TaxExempt.deemedSecurity n ↔
   TaxExempt.acceptablePrice n.price n.source ∧ n.issueOutstanding>0 ∧ n.trustAssets>0 ∧
   n.heldByTrust*100≤25*n.issueOutstanding ∧ 50*n.issueOutstanding≤100*n.independentHoldings ∧
   100*n.heldRelatedObligations≤25*n.trustAssets := by
   simp [TaxExempt.deemedSecurity];grind

theorem independent_approval (e : TaxExempt.Approval) :
   TaxExempt.employerException e ↔
      (e.brandNewOrRenewed → 50*e.employerAssets<100*e.federallyBarredAsSecurity ∧
       e.independentTrustees<2*e.approvedInWriting ∧ ¬e.previousRefusal ∧
       100*e.unsecuredDisregardingDeemedSecurity≤25*e.trustAssets) := by
   simp [TaxExempt.employerException];grind

/-- Loans are already partitioned into disjoint advances; for
    the same-plan rule only induced or foreseeable debt counts. -/
inductive PlanLoan where
   | realty (supplementalOrAllTitleSharesAcquiredBySupplementalBefore1961 : Bool)
         (leaseDate debtDate : Nat) (connected necessaryToLease : Bool) (principal : Nat)
   | trusts (both23701nInSamePlan : Bool) (loan incurredToLend beforeButFor afterForeseeableButFor : Nat)
   deriving Repr,ToJson,FromJson

def indebtedness : PlanLoan → Nat
   | .realty eligible lease debt connected needed p =>
        if eligible && lease<19610101 && (if debt<19610101 then connected else needed) then 0 else p
   | .trusts same p a b c => if same then min p (a+b+c) else p

def chargeableDebt (s : PlanLoan) (n : Nat) : Prop :=
   match s with
   | .realty eligible lease date connected needed amount =>
        n=(if eligible ∧ lease<19610101 ∧
          ((date<19610101 ∧ connected) ∨ (19610101≤date ∧ needed)) then 0 else amount)
   | .trusts same principal immediate past future =>
       n≤principal ∧ (¬same → n=principal) ∧
          (same → n≤immediate+past+future ∧ (n=principal ∨ n=immediate+past+future))

theorem qualifying_indebtedness (s : PlanLoan) (n : Nat) :
   some (indebtedness s)=some n ↔ chargeableDebt s n := by
   cases s <;> simp [indebtedness,chargeableDebt] <;> grind

def religiousTrust (trust : Bool) : UnderReview :=
   ⟨.charity,true,trust,false,false,false,false⟩

def relatedBond (bp : Nat) : Proposed :=
   let old := TaxExempt.acquired bp
   ⟨⟨.supplementalTrust,false,true,false,false,false,false⟩,old.party,old.event⟩
end TaxLaw.EntityIncomeLaw
