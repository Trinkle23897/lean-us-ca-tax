import TaxLaw.ProjectTransfer
import TaxLaw.ProfessionalConsumer
namespace TaxLaw.GoodsLaw
open Lean
inductive Arrangement where
   | safeHarbor168f8 | saleLeasebackWithSafeHarbor | leaseLeasebackWithSafeHarbor | other
   deriving Repr,DecidableEq,ToJson,FromJson
def commuter (x : Bool × Arrangement) := x.1 && x.2 != .other
theorem code1954_vehicle103b9 (x : Bool × Arrangement) (v : Bool) :
    some (commuter x) = some v ↔ Identifies (x.1 ∧
     (x.2 = .safeHarbor168f8 ∨ x.2 = .saleLeasebackWithSafeHarbor ∨ x.2 = .leaseLeasebackWithSafeHarbor)) v := by
   apply answers;cases p : x.2 <;> simp [commuter,p]
structure University where
   retailerMotorLoanToEmployee : Bool
   ucAndChancellorApproval : Bool
   csuAndPresidentApproval : Bool
   exclusiveUse : Bool
   independenceFromAutoBusinessShown : Bool
   comparableTaxOnFairRentalForWholePeriod : Nat
   deriving Repr,ToJson,FromJson
def college (x : University) :=
   if x.retailerMotorLoanToEmployee && (x.ucAndChancellorApproval || x.csuAndPresidentApproval) &&
     x.exclusiveUse && x.independenceFromAutoBusinessShown
   then some x.comparableTaxOnFairRentalForWholePeriod else none
theorem approved_automotive_loan (u : University) (v : Option Nat) :
  some (college u) = some v ↔ ∀ n, v = some n ↔
    u.retailerMotorLoanToEmployee ∧ u.exclusiveUse ∧ u.independenceFromAutoBusinessShown ∧
     (u.ucAndChancellorApproval ∨ u.csuAndPresidentApproval) ∧ n = u.comparableTaxOnFairRentalForWholePeriod := by
  apply givesOption;intro n;simp [college];grind
structure Volunteer where
   saleOn : California.Date
   sellsTangibleForProfitSolelyToFurtherPurpose : Bool
   anyRegularSalary : Bool
   fireAndEmergencyPurposeInArea : Bool
   regularlyOrganizedAndExempt23701dOrFOr501c3Or4 : Bool
   recognitionAndSupportByLocalGovernment : Bool
   exclusivelyFireFunctionsPublicBenefitAndReduceGovernmentBurden : Bool
   lastYearGoodsReceiptsCents : Nat
   yearBeforeLastGoodsReceiptsCents : Nat
   deriving Repr,ToJson,FromJson
def department (z : Volunteer) :=
   if !z.saleOn.valid || z.saleOn.stamp < 20251001 || z.saleOn.year ≥ 2031 then none
   else some (Shops.volunteer ⟨z.saleOn.year,
          z.fireAndEmergencyPurposeInArea && z.regularlyOrganizedAndExempt23701dOrFOr501c3Or4 &&
          z.recognitionAndSupportByLocalGovernment && z.exclusivelyFireFunctionsPublicBenefitAndReduceGovernmentBurden,
          z.anyRegularSalary,z.sellsTangibleForProfitSolelyToFurtherPurpose,z.lastYearGoodsReceiptsCents/100,
          z.yearBeforeLastGoodsReceiptsCents/100⟩)
theorem two_high_years_to_disqualify (x : Volunteer) (v : Bool) :
    department x = some v ↔ x.saleOn.valid ∧ 20251001 ≤ x.saleOn.stamp ∧ x.saleOn.year < 2031 ∧
    Identifies (x.fireAndEmergencyPurposeInArea ∧ ¬x.anyRegularSalary ∧
      x.regularlyOrganizedAndExempt23701dOrFOr501c3Or4 ∧ x.recognitionAndSupportByLocalGovernment ∧
      x.exclusivelyFireFunctionsPublicBenefitAndReduceGovernmentBurden ∧
      x.sellsTangibleForProfitSolelyToFurtherPurpose ∧
      ¬(x.lastYearGoodsReceiptsCents ≥ 10000000 ∧ x.yearBeforeLastGoodsReceiptsCents ≥ 10000000)) v := by
    unfold department
    split
    · grind
    · rw [Option.some.injEq,Bool.eq_iff_iff];simp [Shops.volunteer,Identifies];grind
def annualLossEstimateReport9795 (year : Nat) : Option California.Date :=
   if 2026 ≤ year ∧ year ≤ 2031 then some ⟨year-1,12,31⟩ else none
theorem report_before_year (year : Nat) (d : California.Date) :
    annualLossEstimateReport9795 year = some d ↔ 2026 ≤ year ∧ year ≤ 2031 ∧
            d.year+1=year ∧ d.month=12 ∧ d.day=31 := by
   cases d; simp [annualLossEstimateReport9795];grind
end TaxLaw.GoodsLaw
