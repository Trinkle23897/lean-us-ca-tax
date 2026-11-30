import TaxLaw.HsaContributionMonths

namespace TaxLaw.IncomeDeductionsLaw
open Lean CodeConstructionLaw

structure HsaTrust where
  domesticForQualifiedExpensesExclusively : Bool
  validWrittenDepositRestrictions : Bool
  bankInsurerOrApprovedTrustee : Bool
  lifeInsuranceInvestmentForbidden : Bool
  comminglingOnlyInCommonTrustOrInvestmentFund : Bool
  nonforfeitable : Bool
  custodialUnder408h : Bool
  hasCeased : Bool
  ubti511 : Bool
  deemedDistribution408e2Or4 : Nat
  validRollover223or220 : Bool
  offeredInCash : Bool
  calendarDepositsBeforeOffer : Nat
  offered : Nat
  deriving Repr, ToJson, FromJson

def qualifiedTrust (t : HsaTrust) :=
  t.domesticForQualifiedExpensesExclusively && t.validWrittenDepositRestrictions &&
    t.bankInsurerOrApprovedTrustee && t.lifeInsuranceInvestmentForbidden &&
    t.comminglingOnlyInCommonTrustOrInvestmentFund && t.nonforfeitable && !t.hasCeased
def depositCap := HSA.yearly 55 .family
def acceptableDeposit (t : HsaTrust) :=
  if !qualifiedTrust t then 0
  else if t.validRollover223or220 then t.offered
  else if t.offeredInCash then min t.offered (depositCap - t.calendarDepositsBeforeOffer)
  else 0
theorem trust_limit_before_individual_limit (t : HsaTrust) (ordinary : ¬t.validRollover223or220) :
    acceptableDeposit t ≤ depositCap - t.calendarDepositsBeforeOffer := by
  simp only [acceptableDeposit,ite_eq_right ordinary]
  split <;> try omega
  split <;> omega

inductive MedicalPayment where
  | care213d | menstrualProduct | federallyRequiredContinuation | qualifiedLongTermCare
  | whileReceivingUnemployment | healthInsurance | medicareSupplement
  | directCareArrangementPremium | other
  deriving DecidableEq, Repr, ToJson, FromJson

structure HealthExpense where
  kind : MedicalPayment
  beneficiarySpouseOrModified152Dependent : Bool
  afterHsaEstablished : Bool
  paidByBeneficiary : Bool
  atLeast65 : Bool
  /-- For qualified long-term care, keep only the amount under §213(d)(10). -/
  paidWithinApplicableLimits : Nat
  reimbursedOrAlreadyDeducted : Nat
  deriving Repr, ToJson, FromJson

def eligibleMedicalKind (x : HealthExpense) :=
  match x.kind with
  | .healthInsurance => x.atLeast65
  | .medicareSupplement | .other | .directCareArrangementPremium => false
  | _ => true

def medicalBeforeDistribution (e : HealthExpense) :=
  if e.beneficiarySpouseOrModified152Dependent && e.paidByBeneficiary && e.afterHsaEstablished &&
     eligibleMedicalKind e then e.paidWithinApplicableLimits - e.reimbursedOrAlreadyDeducted
  else 0

theorem no_reimbursement_twice (e : HealthExpense) :
    medicalBeforeDistribution e + min e.reimbursedOrAlreadyDeducted e.paidWithinApplicableLimits ≤
      e.paidWithinApplicableLimits := by
  unfold medicalBeforeDistribution
  split <;> omega
theorem supplement_never_qualifies_by_age (e : HealthExpense) :
    medicalBeforeDistribution {e with kind := .medicareSupplement, atLeast65 := true} = 0 := by
  simp [medicalBeforeDistribution,eligibleMedicalKind]

def eligibleMedical (xs : List HealthExpense) := (xs.map medicalBeforeDistribution).sum

def trustRows (t : HsaTrust) (xs : List HealthExpense) : List (List (Norm Effect)) :=
  let money := fun (test : Bool) n => [clause test False (Effect.dollars n)]
  let row := fun (test : Bool) text => [clause test False (Effect.instruction text)]
  let category := fun kind => xs.any fun x => x.kind == kind
  let insurance := fun (s : MedicalPayment) => s != .care213d && s != .menstrualProduct && s != .other
  let protection := xs.any fun x => insurance x.kind && eligibleMedicalKind x
  let contribution := qualifiedTrust t && !t.validRollover223or220
  [row true "Further definitions.",
   row (qualifiedTrust t) "Domestic medical trust or qualifying custodial account.",
   money true (acceptableDeposit t),
   row (contribution && !t.offeredInCash) "Do not accept a noncash deposit.",
   money contribution (depositCap - t.calendarDepositsBeforeOffer),
   money contribution (HSA.yearly 0 .family),
   money contribution (catchupSchedule 2025),
   row t.bankInsurerOrApprovedTrustee "Required trustee status.",
   row t.lifeInsuranceInvestmentForbidden "No life insurance contracts.",
   row t.comminglingOnlyInCommonTrustOrInvestmentFund "Pooling confined to common funds.",
   row t.nonforfeitable "Nonforfeitable interest.",
   money true (eligibleMedical xs),
   row (xs.any fun x => insurance x.kind && !eligibleMedicalKind x) "Disallow these premiums.",
   row protection "Apply insurance exceptions, subject to medical qualification.",
   row (category .federallyRequiredContinuation) "Federal continuation coverage.",
   row (category .qualifiedLongTermCare) "Qualifying long-term care subject to limits.",
   row (category .whileReceivingUnemployment) "Health plan during qualifying unemployment compensation.",
   row (xs.any fun x => x.kind == .healthInsurance && x.atLeast65) "Health coverage other than Medigap at qualifying age.",
   [clause (category .directCareArrangementPremium) True
       (.instruction "Direct primary care insurance exception effective after 2025.")],
   row (category .menstrualProduct) "Qualifying menstrual care product treated as medical care.",
   row true "Beneficiary is the person for whom the account was established.",
   row true "Apply analogous IRA rules.",
   row t.validRollover223or220 "No deduction for the rollover.",
   row true "Apply §219(f)(3) contribution timing up to the unextended return deadline.",
   row true "Apply §219(f)(5) to employer payments subject to the §106(d) exception.",
   row true "Apply §408(g) without community-property splitting.",
   row t.custodialUnder408h "Apply the custodial account rule.",
   [clause (qualifiedTrust t) False (.instruction "Income tax exemption."),
    clause (qualifiedTrust t ∧ t.ubti511) False (.instruction "Unrelated business tax still applies.")],
   money (t.deemedDistribution408e2Or4 > 0) t.deemedDistribution408e2Or4]

def ordinaryTrust : HsaTrust :=
  ⟨true,true,true,true,true,true,false,false,false,0,false,true,500,4800⟩

end TaxLaw.IncomeDeductionsLaw
