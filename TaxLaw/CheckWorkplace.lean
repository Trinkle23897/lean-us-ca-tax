import TaxLaw.StatutoryCheck

namespace TaxLaw.CheckWorkplace
open Lean StatutoryCheck

/-- One retail construction allowance. The term includes options and related
    agreements counted under §168(i)(3). Expenditure buckets are disjoint. -/
structure Retail where
  wholeMonths : Nat
  additionalFraction : Bool
  sellsGoodsOrServicesToPublic : Bool
  saleOrSupportingSpace : Bool
  specifiedUseAgreedBeforePayment : Bool
  nonresidentialProjectAtSpace : Bool
  section1245Property : Bool
  returnsToLessor : Bool
  cashCents : Nat
  rentReductionCents : Nat
  spentDuringYearCents : Nat
  spentWithinEightAndHalfMonthsCents : Nat
  reimbursedUndepreciatedPriorCostsCents : Nat
  writtenNoticeOfActualUse : Bool
  deriving Repr, ToJson, FromJson

def Retail.received (l : Retail) := l.cashCents + l.rentReductionCents

def Retail.cost (l : Retail) :=
  l.spentDuringYearCents + l.spentWithinEightAndHalfMonthsCents + l.reimbursedUndepreciatedPriorCostsCents

abbrev Eligible (l : Retail) :=
  (0 < l.wholeMonths ∨ l.additionalFraction = true) ∧
  (l.wholeMonths < 180 ∨ (l.wholeMonths = 180 ∧ l.additionalFraction = false)) ∧
  l.sellsGoodsOrServicesToPublic = true ∧ l.saleOrSupportingSpace = true ∧
  l.specifiedUseAgreedBeforePayment = true ∧ l.nonresidentialProjectAtSpace = true ∧
  l.section1245Property = false ∧ l.returnsToLessor = true

structure Treatment where
  excludedCents : Nat
  unexcludedCents : Nat
  lessorNonresidentialCents : Nat
  qualifiedAmountToReport : Bool
  deriving Repr, DecidableEq, ToJson

def allowance (l : Retail) : Outcome Treatment :=
  if Eligible l then
    let used := min l.received l.cost
    let recorded := if l.writtenNoticeOfActualUse then used else l.received
    .ordinary ⟨used, l.received - used, recorded, used > 0⟩
  else .outside

def LeaseLaw (l : Retail) (r : Outcome Treatment) :=
  (¬Eligible l ∧ r = .outside) ∨
  (Eligible l ∧ ∃ n, n ≤ l.received ∧ n ≤ l.cost ∧ (n = l.received ∨ n = l.cost) ∧
    r = .ordinary ⟨n, l.received - n, if l.writtenNoticeOfActualUse then n else l.received, n > 0⟩)

theorem lease_agrees (l : Retail) (r : Outcome Treatment) :
    allowance l = r ↔ LeaseLaw l r := by
  unfold allowance LeaseLaw
  by_cases ok : Eligible l
  · rw [ite_eq_left ok]
    constructor
    · intro h
      exact .inr ⟨ok, min l.received l.cost, by omega, by omega, by omega, h.symm⟩
    · rintro (⟨hn, _⟩ | ⟨_, n, a, b, c, h⟩)
      · exact (hn ok).elim
      · rw [show min l.received l.cost = n by omega]
        exact h.symm
  · rw [ite_eq_right ok]
    constructor
    · exact fun h => .inl ⟨ok, h.symm⟩
    · rintro (⟨_, h⟩ | ⟨h, _⟩)
      · exact h.symm
      · exact (ok h).elim

def retailer : Retail :=
  ⟨180, false, true, true, true, true, false, true, 800000, 200000, 400000, 250000, 50000, false⟩

def construction := rule LeaseLaw allowance lease_agrees retailer

theorem information_to_lessor :
    allowance retailer = .ordinary ⟨700000,300000,1000000,true⟩ ∧
    allowance {retailer with writtenNoticeOfActualUse := true} = .ordinary ⟨700000,300000,700000,true⟩ ∧
    allowance {retailer with additionalFraction := true} = .outside := by decide +kernel

inductive Recipient where
  | employee | spouse | dependent | other
  deriving Repr, DecidableEq, ToJson, FromJson

/-- The ordinary meal benefit and a fixed charge paid out of compensation or
    other funds are disjoint amounts. Convenience is tested without regard to
    price, freedom to decline, or a contractual designation as compensation. -/
structure Meals where
  toWhom : Recipient
  furnishedInKindByEmployer : Bool
  mayElectCashInstead : Bool
  onPremises : Bool
  independentBusinessReason : Bool
  employeesFed : Nat
  employeesWithBusinessReason : Nat
  benefitCents : Nat
  periodicChargePaidCents : Nat
  chargeMandatoryEvenIfDeclined : Bool
  deriving Repr, ToJson, FromJson

structure Camp where
  inForeignCountry : Bool
  remoteWithoutSatisfactoryMarketHousing : Bool
  asCloseToWorkAsPracticable : Bool
  enclaveClosedToPublic : Bool
  normalEmployeeCount : Nat
  deriving Repr, ToJson, FromJson

inductive Employer where
  | school170b1Aii | stateEntityOfPublicSchools
  | healthCenter (hospital170b1Aiii graduateMedicalPayments1886 ownFacultyTeachingResearch : Bool)
  | other
  deriving Repr, ToJson, FromJson

structure Campus where
  employer : Employer
  residenceOnOrNearCampus : Bool
  appraisalDateValid : Bool
  appraisalCents : Nat
  comparableRentTotalCents : Nat
  comparableRentCount : Nat
  employeeRentCents : Nat
  deriving Repr, ToJson, FromJson

structure Housing where
  toWhom : Recipient
  furnishedInKindByEmployer : Bool
  onPremises : Bool
  independentBusinessReason : Bool
  requiredForEmployment : Bool
  benefitCents : Nat
  camp : Option Camp
  campus : Option Campus
  deriving Repr, ToJson, FromJson

inductive Benefit where
  | meal (facts : Meals)
  | lodging (facts : Housing)
  deriving Repr, ToJson, FromJson

inductive Exclusion where
  | meal (benefitCents fixedChargeCents : Nat)
  | lodging (benefitCents : Nat)
  | campus (partsPerCent excludedParts inadequateRentParts : Nat)
  deriving Repr, DecidableEq, ToJson

def countsNeeded := "Reconcile the employee counts at these business premises"
def valuationNeeded := "Obtain the applicable appraisal and comparable nonemployee, nonstudent rents"

def meal (x : Meals) : Outcome Exclusion :=
  if !x.furnishedInKindByEmployer || x.mayElectCashInstead || x.toWhom == .other || !x.onPremises then .outside
  else if x.employeesWithBusinessReason > x.employeesFed then .needs countsNeeded
  else if x.independentBusinessReason ||
      (x.toWhom == .employee && 2*x.employeesWithBusinessReason > x.employeesFed) then
    let fixed := if x.toWhom == .employee && x.chargeMandatoryEvenIfDeclined then x.periodicChargePaidCents else 0
    .ordinary (.meal x.benefitCents fixed)
  else .outside

def Camp.qualifies (c : Camp) :=
  c.inForeignCountry && c.remoteWithoutSatisfactoryMarketHousing && c.asCloseToWorkAsPracticable &&
  c.enclaveClosedToPublic && c.normalEmployeeCount ≥ 10

def school : Employer → Bool
  | .school170b1Aii | .stateEntityOfPublicSchools => true
  | .healthCenter a b c => a && b && c
  | .other => false

/-- The mean rent and five percent of appraisal are compared exactly. -/
def campus (value : Nat) (c : Campus) : Outcome Exclusion :=
  if !school c.employer || !c.residenceOnOrNearCampus then .outside
  else if !c.appraisalDateValid || c.comparableRentCount == 0 then .needs valuationNeeded
  else
    let units := 20 * c.comparableRentCount
    let target := min (c.appraisalCents * c.comparableRentCount) (20 * c.comparableRentTotalCents)
    let gap := target - units * c.employeeRentCents
    .special (.campus units (units * value - gap) gap)

def lodging (x : Housing) : Outcome Exclusion :=
  if !x.furnishedInKindByEmployer || x.toWhom == .other then .outside
  else if x.independentBusinessReason && x.requiredForEmployment &&
      (x.onPremises || x.camp.any Camp.qualifies) then .ordinary (.lodging x.benefitCents)
  else (x.campus.map (campus x.benefitCents)).getD .outside

def run : Benefit → Outcome Exclusion
  | .meal x => meal x
  | .lodging x => lodging x

def MealsLaw (x : Meals) (r : Outcome Exclusion) :=
  if x.furnishedInKindByEmployer = true ∧ x.mayElectCashInstead = false ∧
      x.toWhom ≠ .other ∧ x.onPremises = true then
    if x.employeesWithBusinessReason > x.employeesFed then r = .needs countsNeeded
    else if x.independentBusinessReason = true ∨
        (x.toWhom = .employee ∧ x.employeesFed < 2*x.employeesWithBusinessReason) then
      r = .ordinary (.meal x.benefitCents
        (if x.toWhom = .employee ∧ x.chargeMandatoryEvenIfDeclined = true then x.periodicChargePaidCents else 0))
    else r = .outside
  else r = .outside

def LodgingLaw (x : Housing) (r : Outcome Exclusion) :=
  if x.furnishedInKindByEmployer = true ∧ x.toWhom ≠ .other then
    if x.independentBusinessReason = true ∧ x.requiredForEmployment = true ∧
        (x.onPremises = true ∨ x.camp.any Camp.qualifies = true) then
      r = .ordinary (.lodging x.benefitCents)
    else match x.campus with
      | none => r = .outside
      | some c => r = campus x.benefitCents c
  else r = .outside

def EmployerLaw : Benefit → Outcome Exclusion → Prop
  | .meal x => MealsLaw x
  | .lodging x => LodgingLaw x

theorem benefits_agree (x : Benefit) (r : Outcome Exclusion) : run x = r ↔ EmployerLaw x r := by
  cases x with
  | meal x => simp [run, meal, EmployerLaw, MealsLaw] <;> grind
  | lodging x =>
    cases hc : x.campus <;> simp [run, lodging, EmployerLaw, LodgingLaw, hc] <;> grind

def canteen : Meals := ⟨.employee, true, false, true, false, 10, 6, 700, 225, true⟩

def furnished := rule EmployerLaw run benefits_agree (.meal canteen)

theorem strict_majority :
    meal canteen = .ordinary (.meal 700 225) ∧
    meal {canteen with chargeMandatoryEvenIfDeclined := false} = .ordinary (.meal 700 0) ∧
    meal {canteen with mayElectCashInstead := true} = .outside ∧
    meal {canteen with employeesWithBusinessReason := 5} = .outside := by decide +kernel

end TaxLaw.CheckWorkplace
