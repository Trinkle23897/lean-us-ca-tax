import TaxLaw.TippedStaffAllocations

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

structure MonthlyTipReport where
  month : Nat
  retainedCashTipsCents : Nat
  coveredWagesOrRail : Bool
  assessedOnReportsCents : Nat
  collectibleCents : Nat
  closed : List California.Date := []
  establishment : Option RestaurantSales := none
  deriving Repr, ToJson, FromJson

def monthlyTipDeadline (x : MonthlyTipReport) : Option California.Date := do
  guard (x.month>0 && x.month≤12 && x.closed.all (·.valid) &&
    x.coveredWagesOrRail && x.retainedCashTipsCents≥2000)
  Returns.following ⟨2025+x.month/12,1+x.month%12,10⟩ x.closed

def establishmentRows (o : Option RestaurantSales) (closed : List California.Date) : CreditRows :=
  let normal := o.bind allocateTippedStaff
  let info := normal.getD ⟨false,0,0,0,[],[]⟩
  let x := o.getD sampleRestaurant
  let large := info.large
  let under : Bool := large && info.distributeCents>0
  let firstYear := match x.staffing with | .opening _ => true | _ => false
  let date := requestedStatement none closed
  let contract := x.basis == .validGoodFaithAgreement
  [[note large "File annual Form 8027 with the sums for the year's allocation periods",
    requireReview (o.isSome && normal.isNone) "Reconcile allocable sales, staffing, valid shares and rate"],
   [payInCents large (netTipReceipts x)],[payInCents large x.chargedWithTipsCents],
   [payInCents large x.chargedTipsCents],
   [payInCents large (info.reported+x.servicePayUnderTenCents)],
   [payInCents large info.reported],[payInCents large x.servicePayUnderTenCents],
   [payInCents large info.distributeCents] ++ info.eachPerson.map (payInCents large),
   [note large "Furnish annual allocation statement to each employee"],
   [note large "Employer name and address"],[note large "Employee name"],
   [note large "Report annual allocated tips separately in W-2 box 8"],
   [clause (large && date.isSome) False (.date (date.getD ⟨2026,1,31⟩))],
   [payInCents under info.distributeCents],[payInCents large info.minimumCents],
   [payInCents large info.reported],[note under "Allocate the period shortfall"],
   [note (under && contract) "Use verified written good-faith shares"],
   [note (under && !contract) "Prorate by direct shortfalls using receipts or eligible hours"],
   [rateWhen (large && x.approvedRateBP.isSome) (x.approvedRateBP.getD 800)],
   [note large "Large food or beverage operation"],
   [note (o.isSome && x.foodBeveragesOnPremises) "Consumption on the premises"],
   [note (o.isSome && x.customaryTips) "Customer tipping customary"],
   [note (o.isSome && !firstYear && (staffThreshold x).getD false) "Typical prior-year day exceeds 80 staff hours"],
   [note normal.isSome "Aggregate related operations and omit owners of at least 50% by value"],
   [note under "Employer protected on allocations made under the regulations"],
   [payInCents large (x.allCents-netTipReceipts x)],[payInCents large x.carryoutCents],
   [payInCents large x.serviceAtLeastTenCents],
   [note (o.isSome && firstYear) "Apply after two consecutive prior months each above 80 hours per day"],
   [note (large && x.cpeo) "Customer reports for worksite employees. CPEO supplies necessary information."]]

def monthlyTipRows (x : MonthlyTipReport) : CreditRows :=
  let due := monthlyTipDeadline x
  let short := x.assessedOnReportsCents-x.collectibleCents
  [[payInCents due.isSome x.retainedCashTipsCents,
    clause due.isSome False (.date (due.getD ⟨2026,1,10⟩)),
    requireReview (!(x.month>0 && x.month≤12 && x.closed.all (·.valid))) "Verify the month and applicable holidays"],
   [payInCents (short>0) short,note (short>0) "Furnish uncollected tip tax and file required duplicate"]] ++
   establishmentRows x.establishment x.closed

inductive WorkerRecords where
  | wageDisclosure (x : StatementEmployer)
  | tippedDisclosure (x : MonthlyTipReport)
  deriving Repr, ToJson, FromJson

def disclosurePlan : WorkerRecords → Plan CreditEffect
  | .wageDisclosure x => ⟨"US:6051",individualStatementRows x⟩
  | .tippedDisclosure x => ⟨"US:6053",monthlyTipRows x⟩

abbrev employerRecordsRule := readPlan disclosurePlan
theorem employerRecords_cases (k : String) (x : WorkerRecords) (v : Judgments CreditEffect) :
    resolve (employerRecordsRule k) x = some v ↔ permits (employerRecordsRule k) x v :=
  prescribed_effect _ _ _

def lastMonthTips (cents : Nat) : MonthlyTipReport :=
  ⟨12,cents,true,if cents≥2000 then 153 else 0,0,[],some sampleRestaurant⟩

theorem monthly_cash_tip_reporting_trigger :
    monthlyTipDeadline (lastMonthTips 1999) = none ∧
    monthlyTipDeadline (lastMonthTips 2000) = some ⟨2026,1,12⟩ := by decide +kernel

end TaxLaw.BusinessCreditsLaw
