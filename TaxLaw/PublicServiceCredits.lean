import TaxLaw.PortableTrustRules
namespace TaxLaw.RetirementLaw
open Lean
/-- §415(n)(3)(A) includes periods without service and credit
    increasing benefits for service already credited. -/
structure Service where
  recognizedForBenefit : Bool
  alreadyCredited : Bool
  increasesEarlierBenefit : Bool
  onlyViaVoluntaryAdditionalContribution : Bool
  requiredByPlan : Nat
  necessaryToFundBenefit : Nat
  deriving Repr, ToJson, FromJson

def permissive (x : Service) :=
  x.recognizedForBenefit && (!x.alreadyCredited || x.increasesEarlierBenefit) &&
   x.onlyViaVoluntaryAdditionalContribution && x.requiredByPlan ≤ x.necessaryToFundBenefit

def EligibleService (x : Service) :=
  x.recognizedForBenefit ∧ (x.alreadyCredited → x.increasesEarlierBenefit) ∧
     x.onlyViaVoluntaryAdditionalContribution ∧ x.requiredByPlan ≤ x.necessaryToFundBenefit

theorem increased_prior_credit (x : Service) (v : Bool) :
    some (permissive x) = some v ↔ (v ↔ EligibleService x) := by
  cases v <;> simp [permissive,EligibleService] <;> grind

inductive ServiceType where
  | governmentOtherThanMilitaryOrRepayment | school170ElementaryOrSecondary
  | associationOfGovernmentEmployees | recognizedMilitaryOtherThan414u | other
  deriving Repr, DecidableEq, ToJson, FromJson

def unqualified (q : ServiceType × Bool) :=
  match q.1 with
  | .other => true
  | .recognizedMilitaryOtherThan414u => false
  | _ => q.2

theorem overlapping_retirement_benefits (q : ServiceType × Bool) (v : Bool) :
    some (unqualified q) = some v ↔
    (v ↔ q.1 = .other ∨ (q.2 ∧ q.1 ∈ [ServiceType.governmentOtherThanMilitaryOrRepayment,
        .school170ElementaryOrSecondary,.associationOfGovernmentEmployees])) := by
  cases h:q.1 <;> simp [unqualified,h] <;> grind

/-- Participation and aggregate nonqualified credit in full
    months. This is the failure test outside §415(n)(3)(D)(i). -/
def fiveYears (q : Nat × Nat) := q.1 == 0 || (q.1 ≤ 60 && q.2 ≥ 60)

theorem no_early_nonqualified_credit (q : Nat × Nat) (v : Bool) :
    some (fiveYears q) = some v ↔
      (v = false ↔ (60 < q.1 ∨ (0 < q.1 ∧ q.2 < 60))) := by
  cases v <;> simp [fiveYears] <;> omega

structure Repay where
  refundedUponForfeiture : Bool
  sameGovernmentalPlan : Bool
  otherGovernmentalPlanStateOrLocalEmployerInSameState : Bool
  deriving Repr, ToJson, FromJson

def ignoredRepayment (r : Repay) :=
  r.refundedUponForfeiture && (r.sameGovernmentalPlan ||
        r.otherGovernmentalPlanStateOrLocalEmployerInSameState)

inductive Purpose where
  | credit (request : Service)
  | repayContributionsIncludingInterest (source : Repay)
  | other
  deriving Repr, ToJson, FromJson

inductive TransferRule where
  | excludedAndTargetDistributionRules | excludedAsRepayment | neither
  deriving Repr, DecidableEq, ToJson, FromJson

def useFunds : Purpose → TransferRule
  | .credit x => if permissive x then .excludedAndTargetDistributionRules else .neither
  | .repayContributionsIncludingInterest r =>
     if ignoredRepayment r then .excludedAsRepayment else .neither
  | .other => .neither

structure DirectTrust where
  directTrusteeToTrustee : Bool
  from403bOr457Plan : Nat
  definedBenefit : Bool
  destination : Sponsor
  purpose : Purpose
  deriving Repr, ToJson, FromJson

def serviceTransfer (article : Nat) (p : DirectTrust) :=
  if p.directTrusteeToTrustee && p.definedBenefit && government p.destination &&
       p.from403bOr457Plan == article && [403,457].contains article
  then useFunds p.purpose else .neither

def Direct (article : Nat) (p : DirectTrust) :=
  article ∈ [403,457] ∧ article = p.from403bOr457Plan ∧ p.directTrusteeToTrustee ∧
    Governmental p.destination ∧ p.definedBenefit

def TransferConsequences (article : Nat) (p : DirectTrust) (v : TransferRule) :=
  (v = .excludedAndTargetDistributionRules ↔ Direct article p ∧
    ∃ x, p.purpose = .credit x ∧ EligibleService x) ∧
  (v = .excludedAsRepayment ↔ Direct article p ∧
    ∃ r, p.purpose = .repayContributionsIncludingInterest r ∧ r.refundedUponForfeiture ∧
       (r.sameGovernmentalPlan ∨ r.otherGovernmentalPlanStateOrLocalEmployerInSameState))

theorem direct_to_defined_benefit (article : Nat) (p : DirectTrust) (v : TransferRule) :
    some (serviceTransfer article p) = some v ↔ TransferConsequences article p v := by
  have g := (all_tribal_participants p.destination _).mp rfl
  have cr (s : Service) := (increased_prior_credit s _).mp rfl
  cases q:p.purpose <;> cases v <;>
    simp [TransferConsequences,Direct,serviceTransfer,q,useFunds,ignoredRepayment,←g,←cr] <;> grind

/-- Only the §647 amendment, for the established source program.
    When it supplies no rule the result says nothing about other
    enactments, ordinary rollovers or the tax on an actual payment. -/
def toCalifornia (q : Portage × DirectTrust) : Option TransferRule := do
  let allowed ← effectiveRule true q.1
  if !allowed then some .neither else
  match q.1.target with
  | .internalRevenue s => some (serviceTransfer s q.2)
  | _ => none

theorem purchases_and_repayments (q : Portage × DirectTrust) (v : TransferRule) :
    toCalifornia q = some v ↔ q.1.eventDay.valid ∧
       ((ExtendsAct true q.1 ∧ ∃ s, q.1.target = .internalRevenue s ∧
            TransferConsequences s q.2 v) ∨
        (¬ExtendsAct true q.1 ∧ v = .neither)) := by
  simp only [toCalifornia,Bind.bind,Option.bind_eq_some_iff,distributions_and_transfers,
    ←direct_to_defined_benefit]
  cases q.1.target <;> simp <;> grind

def addService : Service := ⟨true,true,true,true,10000,10000⟩
def publicPay (source : Nat) : DirectTrust :=
  ⟨true,source,true,.usStateLocalOrInstrumentality true,.credit addService⟩
end TaxLaw.RetirementLaw
