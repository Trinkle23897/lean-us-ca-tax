import TaxLaw.EmployerServices
import TaxLaw.BusinessCreditEffects

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw

structure CareFacility where
  principalUseChildCare : Bool
  operatorMainHome : Bool
  satisfiesStateAndLocalIncludingLicensing : Bool
  employeeEnrollmentOpen : Bool
  principalBusinessOfTaxpayer : Bool
  enrollees : Nat
  dependentsOfEmployees : Nat
  nondiscriminatoryUseAndEligibility : Bool
  jointlyOwnedOrOperated : Bool
  jointQualificationEstablishedUnder2025Law : Bool
  taxpayerFacility : Bool
  depreciable : Bool
  employeeOrTaxpayerMainHome : Bool
  propertyCosts : Nat
  operationsTrainingAndScholarships : Nat
  contractedDirectCare : Nat
  contractedCareThroughIntermediary : Nat
  fairMarketLimit : Nat
  deriving Repr, ToJson, FromJson

def employeeEnrollment (f : CareFacility) :=
  !f.principalBusinessOfTaxpayer ||
    (0 < f.enrollees && 3*f.enrollees ≤ 10*f.dependentsOfEmployees)
def careQualified (expanded : Bool) (f : CareFacility) :=
  (f.principalUseChildCare || f.operatorMainHome) &&
    f.satisfiesStateAndLocalIncludingLicensing && f.employeeEnrollmentOpen && employeeEnrollment f &&
    f.nondiscriminatoryUseAndEligibility &&
    (!f.jointlyOwnedOrOperated || expanded || f.jointQualificationEstablishedUnder2025Law)
def propertyEligible (f : CareFacility) :=
  f.taxpayerFacility && f.depreciable && !f.employeeOrTaxpayerMainHome
def capitalCost (f : CareFacility) := if propertyEligible f then f.propertyCosts else 0
def operations (f : CareFacility) := if f.taxpayerFacility then f.operationsTrainingAndScholarships else 0
def facilityCost (expanded : Bool) (f : CareFacility) :=
  let contract := f.contractedDirectCare + if expanded then f.contractedCareThroughIntermediary else 0
  if careQualified expanded f then
    min f.fairMarketLimit (capitalCost f + operations f + contract)
  else 0

theorem home_exception_not_capital (f : CareFacility) (home : f.employeeOrTaxpayerMainHome) :
    capitalCost f = 0 := by simp [capitalCost,propertyEligible,home]

/-- Previous §38 credits that reduced tax, net of the counterfactual
    recomputation without (c)(1)(A) costs. For partial casualty restoration
    use a separate event for each allocated portion. -/
structure ChildcareChange where
  taxableYearOfService : Nat
  previouslyUsedDifference : Nat
  unusedCarryAdjustmentCents : Nat
  basisPreviouslyReduced : Bool
  ceased : Bool
  casualtyRestoredTimely : Bool
  disposedInterestWithAllowableCredit : Bool
  writtenAssumption : Bool
  deriving Repr, ToJson, FromJson

def careTrigger (e : ChildcareChange) :=
  (e.ceased && !e.casualtyRestoredTimely) || (e.disposedInterestWithAllowableCredit && !e.writtenAssumption)
def reversalRate (e : ChildcareChange) :=
  if careTrigger e && 0 < e.taxableYearOfService then EmployerCredit.careRecapturePct e.taxableYearOfService else 0
def careTaxCents (e : ChildcareChange) := reversalRate e * e.previouslyUsedDifference
def restoredBasisCents (e : ChildcareChange) :=
  if reversalRate e > 0 && e.basisPreviouslyReduced then careTaxCents e + e.unusedCarryAdjustmentCents else 0

theorem assumption_only_cures_sale (e : ChildcareChange) (promise : e.writtenAssumption) :
    careTrigger e = (e.ceased && !e.casualtyRestoredTimely) := by simp [careTrigger,promise]

structure EmployerCare where
  facilities : List CareFacility
  contractedResourceAndReferral : Nat
  referralNondiscrimination : Bool
  properPropertyCreditCents : Option Nat
  eventsAtClose : List ChildcareChange
  relatedEmployersAndCurrentYearCostsVerified : Bool
  /-- For the separately computed 2026 comparison, use annualized §448(c)
      gross receipts over the preceding five years or lifespan if shorter. -/
  annualizedPriorReceipts : List Nat
  deriving Repr, ToJson, FromJson

def smallCare2026 (q : EmployerCare) :=
  let ys := q.annualizedPriorReceipts
  0 < ys.length && ys.length ≤ 5 && ys.sum ≤ 32000000*ys.length
def carePayments (expand : Bool) (q : EmployerCare) := (q.facilities.map (facilityCost expand)).sum
def referralCosts (q : EmployerCare) :=
  if q.referralNondiscrimination then q.contractedResourceAndReferral else 0
def childCareBill (expand : Bool) (q : EmployerCare) :=
  EmployerCredit.childcare (if expand then 2026 else 2025) (smallCare2026 q)
    (carePayments expand q) (referralCosts q)

theorem care_2025_ceiling (q : EmployerCare) : childCareBill false q ≤ 150000 := by
  exact Nat.min_le_left _ _

def careKnown (q : EmployerCare) :=
  q.relatedEmployersAndCurrentYearCostsVerified &&
    q.facilities.all (fun f => f.dependentsOfEmployees ≤ f.enrollees) &&
    q.eventsAtClose.all (fun e => 0 < e.taxableYearOfService)

def careRows (q : EmployerCare) : CreditRows :=
  let ok := careKnown q
  let count := childCareBill false q
  let fs := q.facilities
  let has := fun (test : CareFacility → Bool) => ok && fs.any test
  let qs := fs.filter (careQualified false)
  let events := q.eventsAtClose
  let hit := fun (test : ChildcareChange → Bool) => ok && events.any test
  let later := fun (s : String) => [clause ok True (CreditEffect.instruction s)]
  let event := hit careTrigger
  let allocated := q.properPropertyCreditCents.any (fun n =>
    n ≤ count*100 && n ≤ 25*(qs.map capitalCost).sum)
  [[money ok count,clause (¬ok) False (.review "Verify enrollments, ownership, grouped costs and service years.")],
   [clause ok False (.rateBps 2500), clause ok True (.instruction "Expanded 40% or 50% rate from 2026.")],
   [clause ok False (.rateBps 1000)],
   [note ok "Apply the 2025 expense-year rules."],
   [money ok 150000,clause ok True (.instruction "Expanded $500,000 or $600,000 ceiling from 2026.")],
   later "Index both ceilings after 2026.",
   later "Apply the index to each ceiling.",
   later "Use the statutory §1(f)(3) base and rounding.",
   [note ok "Qualifying facility and referral expenses."],
   [money ok (carePayments false q)],
   [money ok (qs.map capitalCost).sum,note ok "Qualifying acquisition, building, rehabilitation and expansion costs before the value ceiling."],
   [note (has (·.taxpayerFacility)) "Property for the taxpayer's own facility."],
   [note (has (·.depreciable)) "Depreciation or amortization required."],
   [note (has (·.employeeOrTaxpayerMainHome)) "Principal residence disqualifies capital costs."],
   [money ok (qs.map operations).sum],
   [money ok (qs.map CareFacility.contractedDirectCare).sum,
    clause (has (·.contractedCareThroughIntermediary > 0)) True
      (.instruction "Intermediary expansion after December 2025.")],
   [note ok "Limit facility expenses to the fair market value of care."],
   [clause ok False (.count qs.length)],
   [note (has (·.principalUseChildCare)) "Child care is the principal use."],
   [note (has (·.satisfiesStateAndLocalIncludingLicensing)) "State and local requirements met."],
   [note (has (·.operatorMainHome)) "Operator's residence waives principal-use condition."],
   [note ok "Check additional enrollment and nondiscrimination tests."],
   [note (has (·.employeeEnrollmentOpen)) "Enrollment open to employees."],
   [note (has (fun f => f.principalBusinessOfTaxpayer && employeeEnrollment f))
       "Employee dependents at least 30% of enrollees."],
   [note (has (·.nondiscriminatoryUseAndEligibility)) "No discrimination in favor of highly compensated employees."],
   later "New joint ownership and operation protection begins after 2025.",
   [money ok (referralCosts q)],
   [note (ok && !q.referralNondiscrimination) "Discriminatory referrals excluded."],
   later "Expanded small-business credit under modified §448(c).",
   later "Apply five-taxable-year receipts period.",
   later "Apply corresponding five-year short-history rule.",
   [clause event False (.cents (events.map careTaxCents).sum)],
   [note event "Use service-year recapture percentage of each affected property."],
   [money event ((events.filter careTrigger).map ChildcareChange.previouslyUsedDifference).sum],
   [note event "Rates by year are 100, 100, 100, 85, 70, 55, 40, 25, 10, 10, then 0 percent."],
   [note event "Year one begins with the taxable year the property is placed in service."],
   [note event "Recapture event as of year end."],
   [note (hit (·.ceased)) "Cessation of qualified operation."],
   [note (hit (·.disposedInterestWithAllowableCredit)) "Disposition of credited ownership interest."],
   [note (hit (fun e => e.disposedInterestWithAllowableCredit && e.writtenAssumption))
      "Acquirer assumes prior liability. Continue the original service-year clock."],
   [note event "Increase tax for previously used credit and adjust unused §39 carrybacks and carryovers."],
   [note event "Disregard increase when calculating other credits and §55 tax."],
   [note (hit (fun e => e.ceased && e.casualtyRestoredTimely)) "Relief to the extent of timely casualty restoration."],
   [note ok "Apply common business rules."],
   [note ok "Aggregate §52(a) and (b) employers."],
   [note ok "Allocate under rules analogous to §52(d)."],
   [note ok "Allocate among partners as prescribed."],
   [note ok "Basis and duplicate benefit adjustments."],
   [clause (ok ∧ allocated) False (.cents (q.properPropertyCreditCents.getD 0)),
    clause (ok ∧ ¬allocated) False (.review "Establish the property share of the capped credit for basis reduction.")],
   [clause event False (.cents (events.map restoredBasisCents).sum),
    note event "Increase reduced basis immediately before the recapture event."],
   [money ok count,note ok "Exclude this amount from other deductions and credits."],
   [note true "Treasury provides implementing guidance."]]

def childCareWorkplace (children : Nat) : EmployerCare :=
  let f := CareFacility.mk true false true true true 100 children true false false true true false
    0 800000 0 0 800000
  ⟨[f],0,true,some 0,[⟨4,5000,17500,true,true,false,false,false⟩],true,[32000000]⟩

theorem enrollment_and_payment_dates :
    childCareBill false (childCareWorkplace 29) = 0 ∧
    childCareBill false (childCareWorkplace 30) = 150000 ∧
    childCareBill true (childCareWorkplace 30) = 400000 ∧
    (childCareWorkplace 30).eventsAtClose.map restoredBasisCents = [442500] := by decide +kernel

end TaxLaw.BusinessCreditsLaw
