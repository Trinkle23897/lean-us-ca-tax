import TaxLaw.OptionEvents
namespace TaxLaw.EmployeeStock
open Lean SourceReading
open California (Date)

structure Omitted where
  employedMonths : Nat
  usualWeeklyMinutes : Nat
  usualMonthsInCalendarYear : Nat
  highlyCompensated414q : Bool
  deriving Repr, ToJson, FromJson
def permitted (e : Omitted) :=
  e.employedMonths < 24 || e.usualWeeklyMinutes ≤ 1200 ||
     e.usualMonthsInCalendarYear ≤ 5 || e.highlyCompensated414q

structure Plan where
  employedInGroupAndEligibleStockOnly : Bool
  blocksFivePercentAndLimitsAccrual : Bool
  postGrantValueAndVotePerEntity : List (Ownership × Ownership)
  excludedEmployees : List Omitted
  equalRightsExceptPermittedFormulas : Bool
  adopted : Date
  approved : Date
  grant : Date
  expiration : Date
  continuousEmploymentSinceGrant : Bool
  lastEmployment : Date
  fiveYearTermsAtLeast85PercentOfExercise : Bool
  guarantees85PercentOfLowerFMV : Bool
  grantPriceIfExercisedAtGrantCents : Nat
  grantValueCents : Nat
  peakAnnualGrantValueAccruingAllPlansCents : Nat
  accruedRightsCarriedToOtherOption : Bool
  nontransferableExceptDeathExclusiveLifetimeExercise : Bool
  election83i : Bool
  deriving Repr, ToJson, FromJson

def ownership (p : Plan) :=
  !p.postGrantValueAndVotePerEntity.isEmpty &&
    p.postGrantValueAndVotePerEntity.all (fun r => postGrant r.1 < 500 && postGrant r.2 < 500)
def planOK (p : Plan) :=
  p.employedInGroupAndEligibleStockOnly && p.blocksFivePercentAndLimitsAccrual &&
  ownership p && p.excludedEmployees.all permitted && p.equalRightsExceptPermittedFormulas &&
  (ISO.within p.adopted 12 p.approved || ISO.within p.approved 12 p.adopted) &&
  p.adopted.stamp ≤ p.grant.stamp &&
  ISO.within p.grant (if p.fiveYearTermsAtLeast85PercentOfExercise then 60 else 27) p.expiration &&
  p.guarantees85PercentOfLowerFMV && p.grantValueCents > 0 &&
  85*p.grantValueCents ≤ 100*p.grantPriceIfExercisedAtGrantCents &&
  p.peakAnnualGrantValueAccruingAllPlansCents ≤ 2500000 && !p.accruedRightsCarriedToOtherOption &&
  p.nontransferableExceptDeathExclusiveLifetimeExercise && !p.election83i

structure Lot where
  plan : Plan
  exerciseAndTransfer : Date
  exerciseFMVCents : Nat
  pricePaidCents : Nat
  shares : Nat
  sale : Date
  armsLengthProceedsCents : Nat
  certificateOfDivestiture1043 : Bool
  completeSingleAccrualYearUnrestrictedDirectSale : Bool
  deriving Repr, ToJson, FromJson
def priceOK (p : Plan) (x : Lot) :=
  let base := if p.fiveYearTermsAtLeast85PercentOfExercise then x.exerciseFMVCents
    else min p.grantValueCents x.exerciseFMVCents
  decide (85*base ≤ 100*x.pricePaidCents)
def coveredShares (x : Lot) :=
  let p := x.plan
  let e := x.exerciseAndTransfer
  x.completeSingleAccrualYearUnrestrictedDirectSale && x.shares > 0 && x.sale.valid2025 &&
    [p.adopted,p.approved,p.grant,p.expiration,p.lastEmployment,e,
      ISO.afterMonths p.grant 24,ISO.afterMonths e 12].all Date.valid &&
    p.approved.stamp ≤ e.stamp && p.grant.stamp ≤ e.stamp && e.stamp ≤ p.expiration.stamp &&
    e.stamp ≤ x.sale.stamp && p.grant.stamp ≤ p.lastEmployment.stamp &&
    ISO.employment p.continuousEmploymentSinceGrant p.lastEmployment e false &&
    planOK p && priceOK p x && x.shares*p.grantValueCents ≤ p.peakAnnualGrantValueAccruingAllPlansCents

def discount (x : Lot) := x.shares*(x.plan.grantValueCents-x.plan.grantPriceIfExercisedAtGrantCents)
def costCents (x : Lot) := x.shares*x.pricePaidCents
def purchaseSpread (x : Lot) := x.shares*(x.exerciseFMVCents-x.pricePaidCents)
def qualifiedPay (x : Lot) (saleOrDeathFMV : Nat) :=
  min (discount x) (saleOrDeathFMV-costCents x)
def statutorySale (x : Lot) :=
  approvedTransfer true (ISO.qualifies x.plan.grant x.exerciseAndTransfer x.sale) x.certificateOfDivestiture1043

structure LotIncome where
  metStatutoryPeriodsOrException : Bool
  longTerm : Bool
  compensationCents : Nat
  adjustedBasisCents : Nat
  capitalCents : Int
  noEmployer162Deduction : Bool
  deriving Repr, ToJson, DecidableEq

def splitting (x : Lot) : LotIncome :=
  let qual := statutorySale x
  let w := if qual then qualifiedPay x x.armsLengthProceedsCents else purchaseSpread x
  let basis := costCents x+w
  ⟨qual,decide ((ISO.afterMonths x.exerciseAndTransfer 12).stamp < x.sale.stamp),w,basis,
    (x.armsLengthProceedsCents:Int)-basis,qual⟩
def stockPurchase : Article "US:423" := ⟨direct coveredShares splitting⟩

theorem employee_income_balance (x : Lot) :
    ((splitting x).compensationCents:Int)+(splitting x).capitalCents =
      (x.armsLengthProceedsCents:Int)-costCents x := by simp only [splitting]; omega

theorem espp_loss_without_cap (x : Lot) (h : x.armsLengthProceedsCents ≤ costCents x) :
    qualifiedPay x x.armsLengthProceedsCents = 0 ∧
      (statutorySale x = false → (splitting x).compensationCents = purchaseSpread x) := by
  simp [qualifiedPay,Nat.sub_eq_zero_of_le h,splitting]; grind

theorem five_percent_bar (p : Plan) (a b : Ownership)
    (one : (a,b) ∈ p.postGrantValueAndVotePerEntity) (large : postGrant b ≥ 500) : planOK p = false := by
  have denied : ownership p = false := by simp [ownership]; grind
  simp [planOK,denied]
end TaxLaw.EmployeeStock
