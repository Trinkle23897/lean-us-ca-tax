import TaxLaw.RailLevies
namespace TaxLaw.Payroll
open SourceReading Lean

-- Each row is one (possibly partial) day. Leave period controls
-- §§3131/3132(h), irrespective of a later payment date.
structure LeaveDay where
  dayOfService : Date
  higherPersonalReason5102 : Bool
  eligibleWagesPlusBargainedContributions : Nat
  qualifiedHealthPlanOnAllowedOnly : Nat
  eligibleActualEmployerTaxOnAllowedOnlyCents : Nat
  daysCountedAfterMarch : Nat
  familyDollarsBefore : Nat
  eligibleEmployerDayAndWorkerNoOtherBenefits : Bool
def period (p : LeaveDay) :=
  p.eligibleEmployerDayAndWorkerNoOtherBenefits && p.dayOfService.valid &&
  20210401 ≤ p.dayOfService.stamp && p.dayOfService.stamp ≤ 20210930
def leaveBase (family : Bool) (p : LeaveDay) :=
  min p.eligibleWagesPlusBargainedContributions
     (if family then min 200 (12000-p.familyDollarsBefore)
      else if p.daysCountedAfterMarch ≥ 10 then 0
      else if p.higherPersonalReason5102 then 511 else 200)
def leaveCredit (family : Bool) (p : LeaveDay) :=
  if period p && leaveBase family p > 0 then
    100*(leaveBase family p+p.qualifiedHealthPlanOnAllowedOnly)+p.eligibleActualEmployerTaxOnAllowedOnlyCents
  else 0
def sick : Article "US:3131" := ⟨direct period (leaveCredit false)⟩
def familyPay : Article "US:3132" := ⟨direct period (leaveCredit true)⟩
def associatedPayroll : Article "US:3133" :=
  ⟨direct (fun (f,p) => period p && leaveBase f p > 0)
    (fun x : Bool × LeaveDay => x.2.eligibleActualEmployerTaxOnAllowedOnlyCents)⟩
theorem no_new_days (f : Bool) (p : LeaveDay) (late : p.dayOfService.stamp > 20210930) :
    leaveCredit f p = 0 := by
  have h : ¬ p.dayOfService.stamp ≤ 20210930 := by omega
  simp [leaveCredit,period,h]

-- §3134 compared quarters selected (including any prior-quarter
-- election) and qualified wage determinations established separately.
structure Retention where
  year : Nat
  quarter : Nat
  governmentSuspension : Bool
  receipts : Nat
  comparableReceipts : Nat
  started : Date
  annualAverage : Nat
  qualifiedByWorker : List Nat
  claimSubmitted : Date
  seekingAllowanceOrRefund : Date
  validTradeAndGroupQualifiedUniquePayrollAndHistoricalEvidence : Bool
  deriving Repr, ToJson, FromJson
def crisis (x : Retention) := x.governmentSuspension || 5*x.receipts < 4*x.comparableReceipts
def startup (x : Retention) :=
  x.started.stamp > 20200215 && x.annualAverage ≤ 1000000 &&
    (x.quarter == 4 || !crisis x)
def qualifyingQuarter (x : Retention) :=
  x.year == 2021 && ((x.quarter == 3 && (crisis x || startup x)) ||
                     (x.quarter == 4 && startup x))
def barredAfterOBBB (x : Retention) :=
  x.year == 2021 && (x.quarter == 3 || x.quarter == 4) &&
    x.seekingAllowanceOrRefund.stamp > 20250704 && x.claimSubmitted.stamp > 20240131
structure Assessment where
  quarterEligible : Bool
  startupLimit : Bool
  uncappedCents : Nat
  otherwiseCents : Nat
  cutoffApplies : Bool
  unbarredCents : Nat
  deriving DecidableEq, Repr, ToJson
def retention (x : Retention) : Assessment :=
  let ok := qualifyingQuarter x
  let uncapped := if ok then 70*(x.qualifiedByWorker.map (min 10000)).sum else 0
  let allowed := if startup x then min 5000000 uncapped else uncapped
  ⟨ok,ok && startup x,uncapped,allowed,barredAfterOBBB x,if barredAfterOBBB x then 0 else allowed⟩
def claimValid (x : Retention) :=
  x.validTradeAndGroupQualifiedUniquePayrollAndHistoricalEvidence && x.started.valid &&
  x.quarter > 0 && x.quarter ≤ 4 && x.started.year*12+x.started.month ≤ x.year*12+3*x.quarter &&
  x.claimSubmitted.valid && x.claimSubmitted.year*12+x.claimSubmitted.month > x.year*12+3*x.quarter &&
  x.seekingAllowanceOrRefund.valid && x.seekingAllowanceOrRefund.stamp ≥ x.claimSubmitted.stamp
def ercRule : Article "US:3134" := ⟨direct claimValid retention⟩
def screenERC (p : Retention) : Except String Assessment :=
  if claimValid p then .ok (retention p) else
   .error "Verify historical version, employer group, calendar quarter, claim and qualified wages once per worker."
def startupCredit (quarter : Nat) (feb : Bool) : Retention :=
  ⟨2021,quarter,false,79,100,⟨2020,2,16⟩,1000000,List.replicate 8 12000,
    if feb then ⟨2024,2,1⟩ else ⟨2024,1,31⟩,⟨2025,7,5⟩,true⟩
theorem one_day_late (p : Retention) (closed : barredAfterOBBB p) :
    (retention p).unbarredCents = 0 := by simp [retention,closed]
theorem january_boundary :
    (retention (startupCredit 3 false)).unbarredCents = 5600000 ∧
    (retention (startupCredit 4 false)).unbarredCents = 5000000 ∧
    (retention (startupCredit 4 true)).unbarredCents = 0 := by decide +kernel
end TaxLaw.Payroll
