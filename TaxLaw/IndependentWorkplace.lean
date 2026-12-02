import TaxLaw.CheckWorkplace

namespace TaxLaw.IndependentWorkplace
open CheckWorkplace StatutoryCheck

/-- Count the final partial month when testing the fifteen-year ceiling. -/
def monthsBegun (l : Retail) := l.wholeMonths + if l.additionalFraction then 1 else 0

abbrev retailUse (l : Retail) :=
  l.saleOrSupportingSpace = true ∧ l.sellsGoodsOrServicesToPublic = true ∧
  l.nonresidentialProjectAtSpace = true ∧ l.returnsToLessor = true ∧
  l.section1245Property = false ∧ l.specifiedUseAgreedBeforePayment = true ∧
  1 ≤ monthsBegun l ∧ monthsBegun l ≤ 180

/-- Apply the three expenditure buckets to the allowance and report the unused balance. -/
def predictLease (l : Retail) : Outcome Treatment :=
  if retailUse l then
    let total := l.cashCents + l.rentReductionCents
    let left := total - l.reimbursedUndepreciatedPriorCostsCents -
      l.spentDuringYearCents - l.spentWithinEightAndHalfMonthsCents
    let notified := if l.writtenNoticeOfActualUse then left else 0
    .ordinary ⟨total-left, left, total-notified, left < total⟩
  else .outside

theorem lease_result (l : Retail) : construction.run l = predictLease l := by
  have scope : Eligible l ↔ retailUse l := by
    cases h : l.additionalFraction <;> simp [Eligible, retailUse, monthsBegun, h] <;> grind
  have balance : l.cashCents + l.rentReductionCents - l.reimbursedUndepreciatedPriorCostsCents -
      l.spentDuringYearCents - l.spentWithinEightAndHalfMonthsCents =
      l.received - min l.received l.cost := by unfold Retail.received Retail.cost; omega
  change allowance l = predictLease l
  unfold allowance predictLease
  by_cases ok : Eligible l
  · simp only [ite_eq_left ok, ite_eq_left (scope.mp ok), balance, Retail.received]
    split <;> congr 2 <;> grind
  · simp only [ite_eq_right ok, ite_eq_right (mt scope.mpr ok)]

def cafeteria (x : Meals) : Outcome Exclusion :=
  let n := x.employeesWithBusinessReason
  let otherMeals := x.employeesFed - n
  if x.onPremises ∧ x.toWhom ≠ .other ∧ !x.mayElectCashInstead ∧ x.furnishedInKindByEmployer then
    if x.employeesFed < n then .needs countsNeeded
    else if (x.toWhom = .employee ∧ otherMeals < n) ∨ x.independentBusinessReason then
      .ordinary (.meal x.benefitCents
        (if x.chargeMandatoryEvenIfDeclined ∧ x.toWhom = .employee then x.periodicChargePaidCents else 0))
    else .outside
  else .outside

def foreignCamp (c : Camp) :=
  decide (c.normalEmployeeCount > 9 ∧ c.enclaveClosedToPublic ∧ c.asCloseToWorkAsPracticable ∧
    c.remoteWithoutSatisfactoryMarketHousing ∧ c.inForeignCountry)

def academic : Employer → Bool
  | .other => false
  | .healthCenter hospital payments faculty => decide (faculty ∧ payments ∧ hospital)
  | .school170b1Aii | .stateEntityOfPublicSchools => true

/-- Compute the rent shortfall separately under the 5% and mean-rent tests.
    Choose the smaller positive-part shortfall, in units of 1/(20*n) cent. -/
def campusRent (value : Nat) (c : Campus) : Outcome Exclusion :=
  if c.residenceOnOrNearCampus ∧ academic c.employer then
    let n := c.comparableRentCount
    if c.appraisalDateValid ∧ 0 < n then
      let byValue := n * (c.appraisalCents - 20*c.employeeRentCents)
      let byRent := 20 * (c.comparableRentTotalCents - n*c.employeeRentCents)
      let gap := min byValue byRent
      .special (.campus (20*n) (20*n*value-gap) gap)
    else .needs valuationNeeded
  else .outside

def residence (x : Housing) : Outcome Exclusion :=
  if x.toWhom ≠ .other ∧ x.furnishedInKindByEmployer then
    if (x.onPremises ∨ x.camp.any foreignCamp) ∧ x.requiredForEmployment ∧
        x.independentBusinessReason then .ordinary (.lodging x.benefitCents)
    else match x.campus with
      | some c => campusRent x.benefitCents c
      | none => .outside
  else .outside

def predictBenefit : Benefit → Outcome Exclusion
  | .meal x => cafeteria x
  | .lodging x => residence x

theorem campus_rent (value : Nat) (c : Campus) :
    campus value c = campusRent value c := by
  have institution : school c.employer = academic c.employer := by
    apply Bool.eq_iff_iff.mpr
    cases c.employer <;> simp [academic, school] <;> grind
  have gap (a t n r : Nat) :
      min (a*n) (20*t) - (20*n)*r = min (n*(a-20*r)) (20*(t-n*r)) := by
    rw [Nat.mul_sub_left_distrib, Nat.mul_sub_left_distrib, Nat.mul_comm n a]
    rw [← Nat.mul_assoc n 20 r, Nat.mul_comm n 20, ← Nat.mul_assoc 20 n r]
    omega
  simp [campus, campusRent, institution, gap] <;> grind

theorem benefit_result (x : Benefit) : furnished.run x = predictBenefit x := by
  change run x = predictBenefit x
  apply (benefits_agree x _).2
  cases x with
  | meal x =>
    have majority : x.employeesFed - x.employeesWithBusinessReason < x.employeesWithBusinessReason ↔
        x.employeesFed < 2*x.employeesWithBusinessReason := by omega
    simp [predictBenefit, cafeteria, EmployerLaw, MealsLaw, majority] <;> grind
  | lodging x =>
    have hc (c : Camp) : Camp.qualifies c = foreignCamp c := by
      apply Bool.eq_iff_iff.mpr
      simp [Camp.qualifies,foreignCamp]
      grind
    cases h : x.campus <;>
      simp [predictBenefit, residence, EmployerLaw, LodgingLaw, funext hc, h, campus_rent] <;> grind

theorem partial_month_and_notice :
    let x := {retailer with
      wholeMonths := 179, additionalFraction := true,
      cashCents := 5000000, rentReductionCents := 0, spentDuringYearCents := 4000000,
      spentWithinEightAndHalfMonthsCents := 0, reimbursedUndepreciatedPriorCostsCents := 0}
    allowance x = .ordinary ⟨4000000,1000000,5000000,true⟩ ∧
    allowance {x with writtenNoticeOfActualUse := true} = .ordinary ⟨4000000,1000000,4000000,true⟩ ∧
    allowance {x with wholeMonths := 180} = .outside := by decide +kernel

theorem employees_and_family :
    run (.meal {canteen with benefitCents := 0}) = .ordinary (.meal 0 225) ∧
    run (.meal {canteen with toWhom := .spouse}) = .outside ∧
    run (.meal {canteen with toWhom := .dependent, independentBusinessReason := true}) =
      .ordinary (.meal 700 0) := by decide +kernel

theorem camp_is_a_location_rule :
    let remote : Camp := ⟨true,true,true,true,10⟩
    let home : Housing := ⟨.employee,true,false,true,true,90000,some remote,none⟩
    run (.lodging home) = .ordinary (.lodging 90000) ∧
    run (.lodging {home with camp := some {remote with normalEmployeeCount := 9}}) = .outside ∧
    run (.lodging {home with requiredForEmployment := false}) = .outside := by decide +kernel

/-- Publication 525 (2025), example 4. Supply a $14,000 gross rental
    value for the residual benefit and two comparable rents averaging $14,000. -/
theorem campus_housing_example :
    let c : Campus := ⟨.school170b1Aii,true,true,20000000,2800000,2,800000⟩
    let home : Housing := ⟨.employee,true,true,false,false,600000,none,some c⟩
    run (.lodging home) = .special (.campus 40 (40*400000) (40*200000)) ∧
    run (.lodging {home with benefitCents := 300000, campus := some {c with employeeRentCents := 1100000}}) =
      .special (.campus 40 (40*300000) 0) ∧
    run (.lodging {home with campus := some {c with comparableRentCount := 0}}) = .needs valuationNeeded ∧
    run (.lodging {home with independentBusinessReason := true, requiredForEmployment := true}) =
      .ordinary (.lodging 600000) := by decide +kernel

end TaxLaw.IndependentWorkplace

