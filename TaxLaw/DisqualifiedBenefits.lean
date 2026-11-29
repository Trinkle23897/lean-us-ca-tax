import TaxLaw.KeyEmployeeMedicalFund
namespace TaxLaw.RetirementLaw
open Lean
open EmployeePlan (Fund WelfareEffect)

/-- An actual employer maintains this fund. Benefit amounts,
    prior disallowances and separately attributable employer
    reversions are disjoint. Use of §512 reserve includes income
    on that reserve. The separate-account trigger follows §419A. -/
structure FundUses where
  program : BenefitProgram
  terms : ReservedBenefit
  paidFromRequiredAccount : Bool
  favoredIndividual505b : Bool
  from512ReserveOrReturn : Bool
  benefitCents : Nat
  reversionCents : Nat
  attributableToNeverDeductibleContribution : Nat
  associatedContributionInCarry : Nat
  amountsAndScopeVerified : Bool
  deriving Repr, ToJson, FromJson

abbrev DisqualifiedPayment (q : FundUses) :=
  q.terms.coveredPostRetirementMedicalOrLife ∧ ¬q.from512ReserveOrReturn ∧
    (((reserveEffects q.terms).separateAccountAndUse ∧ ¬q.paidFromRequiredAccount) ∨
     (q.favoredIndividual505b ∧ ¬(reserveEffects q.terms).reserve505RequirementMet))

def documentedBenefits (q : FundUses) :=
  q.amountsAndScopeVerified && q.attributableToNeverDeductibleContribution ≤ q.reversionCents &&
    (q.attributableToNeverDeductibleContribution != 0 || q.associatedContributionInCarry == 0)

/-- 100% excise payable by the employer and the portion of
    otherwise carried §419(d) contributions struck from the carry. -/
def employerWelfareCharge (q : FundUses) : Option (Nat × Nat) :=
  if !documentedBenefits q then none
  else if !welfareApplies q.program then some (0,0)
  else
    let benefits := if DisqualifiedPayment q then q.benefitCents else 0
    some (benefits+(q.reversionCents-q.attributableToNeverDeductibleContribution),q.associatedContributionInCarry)

def WelfareRecovery (p : FundUses) (v : Nat × Nat) :=
  documentedBenefits p ∧
    ((¬EmployerPlan419 p.program ∧ v=(0,0)) ∨
     (EmployerPlan419 p.program ∧ v.2=p.associatedContributionInCarry ∧
       (DisqualifiedPayment p → v.1+p.attributableToNeverDeductibleContribution=p.reversionCents+p.benefitCents) ∧
       (¬DisqualifiedPayment p → v.1+p.attributableToNeverDeductibleContribution=p.reversionCents)))

theorem reserve_and_discrimination_limits (p : FundUses) (v : Nat × Nat) :
    employerWelfareCharge p = some v ↔ WelfareRecovery p v := by
  have app := (nonguaranteed_policy_year p.program (welfareApplies p.program)).mp rfl
  by_cases h:documentedBenefits p
  · have rev : p.attributableToNeverDeductibleContribution ≤ p.reversionCents := by
      simp [documentedBenefits] at h;grind
    cases v
    simp [WelfareRecovery,employerWelfareCharge,←app,h]
    grind
  · simp [WelfareRecovery,employerWelfareCharge,h]

/-- Reconcile the item calculation to the existing §419 ledger
    when its benefit and reversion entries describe these same uses. -/
theorem matches_welfare_charge (q : FundUses) (x : Fund) (valid : documentedBenefits q)
    (welfare : welfareApplies q.program)
    (amount : x.postretireeMedicalOrLifeCents=q.benefitCents)
    (retired : q.terms.coveredPostRetirementMedicalOrLife)
    (account : x.keyAccountRequiredNotUsed ↔ (reserveEffects q.terms).separateAccountAndUse ∧ ¬q.paidFromRequiredAccount)
    (discriminates : x.discriminatory505b ↔ q.favoredIndividual505b ∧ ¬q.terms.meets505b)
    (bargain : x.collectiveGoodFaithFinding=q.terms.collectiveGoodFaithFound)
    (old : x.fromExistingReserve512=q.from512ReserveOrReturn)
    (rev : x.employerReversionCents=q.reversionCents)
    (never : x.neverAllowedForReversionCents=q.attributableToNeverDeductibleContribution) :
    employerWelfareCharge q = some (EmployeePlan.employerTax x,q.associatedContributionInCarry) := by
  have d := ((ever_key_since_first_reserve q.terms (reserveEffects q.terms)).mp rfl).2.1
  simp [employerWelfareCharge,EmployeePlan.employerTax,DisqualifiedPayment,valid,welfare,amount,
    account,discriminates,bargain,old,rev,never,retired,d,and_assoc]

/-- The normal limited-account branch of §§419–419A.
    The inputs exclude any §4976(b)(3) barred contributions. -/
def payments419 (x : Fund) := (EmployeePlan.settleFund x).toOption

def Within419 (q : Fund) (r : WelfareEffect) :=
  EmployeePlan.within q ∧ q.employerCount>0 ∧ q.largestNormalContributionBP ≤ 10000 ∧
  q.neverAllowedForReversionCents ≤ q.employerReversionCents ∧
  q.verifiedEarningsNetUndeductedReturnRemovedAndItemsDisjoint ∧
  r.assetLimitCents = EmployeePlan.costBasis q ∧
  r.allowableAdditionCents = min q.additionCents (r.assetLimitCents-q.valueBeforeAdditionCents) ∧
  r.qualifiedCostCents = q.directCostCents+r.allowableAdditionCents-q.afterTaxIncomeCents ∧
  r.deductionCents+r.nextYearCents = q.paidPlusCarryCents ∧
  r.deductionCents ≤ r.qualifiedCostCents ∧
  (r.nextYearCents=0 ∨ r.deductionCents=r.qualifiedCostCents) ∧
  r.employerExciseCents=EmployeePlan.employerTax q

theorem cash_cost_and_next_year (q : Fund) (r : WelfareEffect) :
    payments419 q = some r ↔ Within419 q r := by
  simp only [payments419,EmployeePlan.settleFund]
  split
  · change none = some r ↔ _
    simp_all [Within419];grind
  · change some (WelfareEffect.mk (EmployeePlan.costBasis q) (EmployeePlan.allowedAddition q)
       (EmployeePlan.maxCost q) (EmployeePlan.employerDeduction q)
       (q.paidPlusCarryCents-EmployeePlan.employerDeduction q) (EmployeePlan.employerTax q)) = some r ↔ _
    cases r
    simp_all [Within419,EmployeePlan.maxCost,EmployeePlan.employerDeduction,EmployeePlan.allowedAddition]
    grind

def reversionAndBenefit (old : Bool) : FundUses :=
  ⟨servicesPlan,medicalForOfficer,false,true,old,1000000,500000,200000,155000,true⟩
end TaxLaw.RetirementLaw
