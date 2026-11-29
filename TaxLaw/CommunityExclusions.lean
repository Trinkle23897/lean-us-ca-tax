import TaxLaw.CivilExclusion

namespace TaxLaw.Redress
open SourceReading

inductive Coverage
  | IHSprogram | tribalCareOrReimbursement | tribalPlan | supplementFederal
  deriving DecidableEq

structure Benefit where
  code : Coverage
  providerAndCareQualified : Bool
  memberSpouseOrDependent : Bool
  value : Nat
  alreadyExcludedOrDeductible : Nat

def healthCovered (x : Benefit) :=
  x.providerAndCareQualified && x.alreadyExcludedOrDeductible ≤ x.value &&
  (x.memberSpouseOrDependent || x.code == .IHSprogram || x.code == .supplementFederal)
def incremental (x : Benefit) := x.value-x.alreadyExcludedOrDeductible

theorem no_duplicate_care (x : Benefit) (h : healthCovered x = true) :
    incremental x + x.alreadyExcludedOrDeductible = x.value := by
  simp only [healthCovered,Bool.and_eq_true,decide_eq_true_eq] at h
  unfold incremental; omega

structure Welfare where
  tribalGovernmentProgramIncludingEstablishedCustom : Bool
  guidelinesFavorNoGoverningMember : Bool
  memberSpouseOrDependent : Bool
  generallyAvailableUnderGuidelines : Bool
  promotesWelfareNotLavish : Bool
  compensation : Bool
  culturalItemReimbursementOrHonorariumForTransmittingCulture : Bool
  amount : Nat

def eligibleWelfare (x : Welfare) :=
  x.tribalGovernmentProgramIncludingEstablishedCustom && x.guidelinesFavorNoGoverningMember &&
  x.memberSpouseOrDependent && x.generallyAvailableUnderGuidelines && x.promotesWelfareNotLavish &&
  (!x.compensation || x.culturalItemReimbursementOrHonorariumForTransmittingCulture)

theorem paid_services (x : Welfare) (c : x.compensation = true)
    (h : eligibleWelfare x = true) :
    x.culturalItemReimbursementOrHonorariumForTransmittingCulture = true := by
  simp [eligibleWelfare,c] at h; grind

structure Alaska where
  between646hParties : Bool
  ANCSApayment : Bool
  writtenAndSpecifiedAmountScopeDurationAndRevocability : Bool
  corporationReceivedBeforeAssignment : Bool
  assigned : Nat
  receivedThisYearByTrust : Nat
  character : String

def assignment (x : Alaska) :=
  x.between646hParties && x.ANCSApayment &&
  x.writtenAndSpecifiedAmountScopeDurationAndRevocability &&
  !x.corporationReceivedBeforeAssignment && x.receivedThisYearByTrust ≤ x.assigned

structure Transfer where
  corporationExcludes : Nat
  trustIncludes : Nat
  trustCharacter : String
  corporateDeduction : Nat

def taxedOnce (x : Alaska) : Transfer := ⟨x.assigned,x.receivedThisYearByTrust,x.character,0⟩

def health : Article "US:139D" := ⟨direct healthCovered incremental⟩
def welfare : Article "US:139E" := ⟨direct eligibleWelfare Welfare.amount⟩
def nativeTrust : Article "US:139G" := ⟨direct assignment taxedOnce⟩

structure SCRA where
  qualifiedService : Bool
  caDomicile : Bool
  hereSolelyOnOrders : Bool
  nativeWithReservationResidenceOrDomicile : Bool
  pay : Nat
  federalAGI : Int
  coveredActionByOrAgainstMemberOrSuccessor : Bool
  elapsedDays : Nat
  overlappingServiceDays : Nat
  qualifyingPreServiceDebtDuringService : Bool
  annualInterestBps : Nat

structure Protection where
  daysCounted : Nat
  rateBps : Nat
  presenceCannotEstablishResidence : Bool
  reservationResidentAndPayFromReservation : Bool
  removeFromGrossRateBaseAMTAndCASources : Nat
  AGIForLimits : Int

def protectedAmounts (x : SCRA) : Protection :=
  let exc := if x.caDomicile then 0 else x.pay
  ⟨if x.coveredActionByOrAgainstMemberOrSuccessor then x.elapsedDays - x.overlappingServiceDays
      else x.elapsedDays,
    if x.qualifyingPreServiceDebtDuringService then min 600 x.annualInterestBps else x.annualInterestBps,
    !x.caDomicile && x.hereSolelyOnOrders, x.nativeWithReservationResidenceOrDomicile,
    exc,x.federalAGI-exc⟩

theorem no_rate_increase (x : SCRA) (h : x.caDomicile = false) (extraPay : Nat) :
    (protectedAmounts {x with pay := x.pay+extraPay, federalAGI := x.federalAGI+extraPay}).AGIForLimits =
    (protectedAmounts x).AGIForLimits := by simp [protectedAmounts,h]; omega

def service : Article "CA:17140.5" := ⟨direct
  (fun x => x.qualifiedService && x.overlappingServiceDays ≤ x.elapsedDays) protectedAmounts⟩

inductive FederalExemption
  | overseasLoss | veterans | shipContractor | reserveBank | medalPension | publicHealthOfficers

/-- Routing provisions identify the deciding authority, without granting
    the exemption before its conditions have been established. -/
def authority : FederalExemption → String
  | .overseasLoss => "5 USC 5943"
  | .veterans => "38 USC 5301"
  | .shipContractor => "46 USC 53507"
  | .reserveBank => "12 USC 531"
  | .medalPension => "38 USC 1562(a)-(c)"
  | .publicHealthOfficers => "42 USC 213"

def crossReferences : Article "US:140" := ⟨direct (fun _ => true) authority⟩

structure Automobile where
  specialFederalOrStateTaxAgent : Bool
  otherLawEnforcementTreatment132and274 : Nat × Nat

def officerCar : Article "CA:17135" := ⟨direct Automobile.specialFederalOrStateTaxAgent
  Automobile.otherLawEnforcementTreatment132and274⟩

end TaxLaw.Redress
