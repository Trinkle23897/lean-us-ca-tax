import TaxLaw.ReviewProcedureCommon
import TaxLaw.MandateYear2025
import TaxLaw.InjuryCompensation
import TaxLaw.FactoredAnnuityPayment

namespace TaxLaw.ReviewProcedure
open Lean BusinessCreditsLaw

inductive InsuranceSource where
  | government (program : EssentialPolicy) (limitedBenefitProgram5000A2b2 : Bool)
  | employer (offeredToEmployee selfInsured governmental groupMarket : Bool)
  | individual (stateMarket shortTermLimitedDuration : Bool)
  | grandfathered
  | other
  deriving Repr, ToJson, FromJson

structure MonthlyEnrollment where
  source : InsuranceSource
  enrolledAtLeastOneDay : Bool
  solelyExceptedBenefits : Bool
  separatelyRecognizedByHHS : Bool
  deriving Repr, ToJson, FromJson

def minimumCoverage (x : MonthlyEnrollment) :=
  x.enrolledAtLeastOneDay && !x.solelyExceptedBenefits && (x.separatelyRecognizedByHHS ||
    match x.source with
    | .government p restricted => !restricted &&
      [EssentialPolicy.medicareA,.medicaid,.chip,.armed,.veterans,.peaceCorps,.nonappropriated].contains p
    | .employer offered selfInsured publicPlan group => offered && (selfInsured || publicPlan || group)
    | .individual state short => state && !short
    | .grandfathered => true
    | .other => false)

structure CoverageEvidence where
  -- Conditions other than direct policy enrollment, including deemed coverage.
  circumstances : PolicyMonth
  enrollments : List MonthlyEnrollment
  deriving Repr, ToJson, FromJson

def CoverageEvidence.asMonth (x : CoverageEvidence) :=
  {x.circumstances with policy := if x.enrollments.any minimumCoverage then .recognizedOther else .uninsured}

structure FederalCoverageYear where
  months : List CoverageEvidence
  -- Months with neither coverage nor another exemption. Two suffice for the
  -- federal test. Next January is disregarded when testing this December.
  priorNovemberDecember : Option (Bool × Bool)
  householdIncome : Nat
  employerPremiumSalaryReduction : Nat
  filingThreshold : Nat
  familyBronzeCapCents : Option Nat
  deriving Repr, ToJson, FromJson

def federalCoverageGap (x : FederalCoverageYear) : Option Mandated.PersonalGap := do
  guard (x.months.length == 12)
  let policies := x.months.map CoverageEvidence.asMonth
  let income := x.householdIncome + x.employerPremiumSalaryReduction
  let measure := fun n => (FederalCoveredMember.mk policies n none).gaps income 1
  if x.householdIncome < x.filingThreshold then return ⟨none,[],1⟩
  match x.priorNovemberDecember with
  | some (nov,dec) => return measure (if !dec then 0 else if nov then 2 else 1)
  | none =>
    let gap := measure 0
    guard (gap == measure 1 && gap == measure 2)
    return gap

/-- §5000A(c)(2),(3) as in effect in 2025. The zero income
    percentage and zero dollar amount apply before the premium ceiling. -/
def cappedFederalPayment (cap : Option Nat) (excessIncomeMonths adultHalfUnits : Nat) :=
  let before := max (0 * excessIncomeMonths) (0 * adultHalfUnits)
  min before (cap.getD before)

theorem zero_for_every_bronze_premium (p : Option Nat) (income units : Nat) :
    cappedFederalPayment p income units = 0 := by simp [cappedFederalPayment]

def federalCoverageTerms (x : FederalCoverageYear) : Findings :=
  let assessed := federalCoverageGap x
  let months := assessed.map (·.penaltyMonths.length) |>.getD 12
  [showIf true (.cents (cappedFederalPayment x.familyBronzeCapCents
    ((x.householdIncome-x.filingThreshold)*months) (2*months))),
   showIf (x.months.length == 12) (.units "months with minimum essential or deemed coverage"
     (x.months.filter (·.asMonth.essential)).length)] ++
  match assessed with
  | none => [showIf true (.missing "Twelve months and relevant gaps in the prior November and December")]
  | some gap =>
    [showIf true (.units "uncovered months after federal exemptions" gap.penaltyMonths.length)] ++
    gap.penaltyMonths.map fun (m : Nat) => showIf true (.units "nonexempt month" m)

def noPolicy : CoverageEvidence := ⟨{policy := .uninsured},[]⟩
def selfInsuredMonth : CoverageEvidence :=
  ⟨{policy := .uninsured},[⟨.employer true true false false,true,false,false⟩]⟩
def unprotectedYear : FederalCoverageYear :=
  ⟨List.replicate 12 noPolicy,some (false,false),100000,0,15750,none⟩
def federalCoverageRule : ReviewEvidence.Rule := ReviewEvidence.rule federalCoverageTerms unprotectedYear

theorem winter_gap_runs_forward_only :
    let winter := {unprotectedYear with months := noPolicy :: List.replicate 10 selfInsuredMonth ++ [noPolicy]}
    (federalCoverageGap {winter with priorNovemberDecember := some (false,true)}).map (·.penaltyMonths) = some [12] ∧
    (federalCoverageGap {winter with priorNovemberDecember := some (true,true)}).map (·.penaltyMonths) = some [1] ∧
    federalCoverageGap {winter with priorNovemberDecember := none} = none ∧
    !(minimumCoverage ⟨.government .medicaid true,true,false,false⟩) ∧
    !(minimumCoverage ⟨.individual true true,true,false,false⟩) := by decide +kernel

inductive RecoveryBasis where
  | suitOrAgreement (damages : HealthPay.Damages)
  | compensationAgreement (statutoryOccupationalInjuryOrSickness : Bool)
      (ageOrServicePensionExcessAndSocialSecurityOffsets : Nat)
  | other
  deriving Repr, ToJson, FromJson

structure PaymentStream where
  rights : FactoredRights
  basis : RecoveryBasis
  recoveryOfAllowed213Deductions : Nat
  dateAndAmountFixedAndDeterminable : Bool
  recipientCanVaryDateOrAmount : Bool
  deriving Repr, ToJson, FromJson

def qualifyingRecovery (x : PaymentStream) : Option Nat := do
  let total := x.rights.totalUndiscountedDollars
  let (kind,gross) ← match x.basis with
    | .suitOrAgreement d => some (HealthPay.Injury.damages d,total)
    | .compensationAgreement true exempted =>
      if exempted ≤ total then some (.workersCompensation,total-exempted) else none
    | _ => some (.workersCompensation,0)
  let claim : HealthPay.Compensation := ⟨kind,gross,x.recoveryOfAllowed213Deductions,0⟩
  guard (HealthPay.verified claim)
  return HealthPay.section104 claim

def factoringInvoice (x : PaymentStream) : Option SettlementTaxes := do
  let excluded ← qualifyingRecovery x
  let total := x.rights.totalUndiscountedDollars
  guard (excluded == 0 || excluded == total)
  assessedRights {x.rights with
    periodicDamagesSuitOrAgreement104a2OrCompensationAgreement104a1 := excluded > 0
    periodicUnder130c2AB := x.dateAndAmountFixedAndDeterminable && !x.recipientCanVaryDateOrAmount}

def streamTerms (x : PaymentStream) : Findings :=
  match qualifyingRecovery x with
  | none => [showIf true (.missing "Actual physical injury, compensation amount and prior medical recoveries")]
  | some amount =>
    [showIf true (.units "stream excluded under §104(a)(1) or (2), dollars" amount)] ++
    match factoringInvoice x with
    | none => [showIf true (.missing "Identify transferred rights and consideration for any separately excludable stream and stable transaction dates")]
    | some bill => [showIf true (.finding "Structured settlement factoring transaction" bill.isCoveredFactoring),
        showIf true (.finding "Qualified advance order" bill.qualifiedOrderExemption),
        showIf true (.cents bill.acquirerExciseCents)]

def injuryStream (workers : Bool) : PaymentStream :=
  let basis := if workers then RecoveryBasis.compensationAgreement true 0
    else .suitOrAgreement ⟨true,false,0,false,false,false,false⟩
  ⟨SpecialTransfers.acquiredRights false false,basis,0,true,false⟩
def recoveryRule (workers : Bool) := ReviewEvidence.rule streamTerms (injuryStream workers)

theorem prior_medical_and_variable_recovery :
    (factoringInvoice (injuryStream true)).map (·.acquirerExciseCents) = some 1000000 ∧
    (factoringInvoice {injuryStream false with recipientCanVaryDateOrAmount := true}).map (·.acquirerExciseCents) = some 0 ∧
    factoringInvoice {injuryStream false with recoveryOfAllowed213Deductions := 50} = none ∧
    qualifyingRecovery {injuryStream false with basis := .suitOrAgreement ⟨true,false,0,true,false,false,false⟩} =
      some 0 := by decide +kernel

end TaxLaw.ReviewProcedure
