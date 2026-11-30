import TaxLaw.TwoMainStreetRounds
import TaxLaw.AnnualUsePurchases

namespace TaxLaw.StateProcedureLaw
open Lean CodeConstructionLaw
open California (Date)
open StateCreditLaw (MonthWork ReservationQueue)

-- One batch groups identical employee-months. Wages must be withheld,
-- counted across related employers once, and clear the competing-credit test.
def averageWorkforce (months : List (List (Nat × MonthWork))) : Option Rat := do
  guard (!months.isEmpty)
  let amounts ← months.flatten.mapM fun (people,work) => do
    let (n,d) ← StateCreditLaw.monthlyUnits work
    return ((people*n : Nat) : Rat) / d
  return amounts.sum / months.length
def workforceGrowth (later : Bool) (fromApril2020 : List (List (Nat × MonthWork))) : Option Nat := do
  guard (fromApril2020.length == if later then 15 else 8)
  let first ← averageWorkforce (fromApril2020.take 3)
  let all ← averageWorkforce (fromApril2020.drop 3)
  let last ← if later then averageWorkforce (fromApril2020.drop 12) else some all
  let exact := 1000 * (min all last - first)
  return (exact.num.toNat + exact.den/2)/exact.den
inductive HiringVenue where
  | part10 | part11 | both | sales | missing
  deriving Repr, DecidableEq, ToJson, FromJson
inductive FirstRoundReservation where
  | sales (allocatedDollars : Nat) | income (reservedDollars : Nat) | absent
  deriving Repr, ToJson, FromJson
def priorRoundReduction : FirstRoundReservation → Nat
  | .sales m | .income m => m
  | .absent => 0
structure HiringApplicant where
  combinedReportRequiredOrAuthorized : Bool
  headCountPrecedingDecember31 : Nat
  secondQuarter2019And2020 : Nat × Nat
  receiptsFor2021 : StateCreditLaw.ComparativeReceipts
  monthlyQualifiedPayrollFromApril2020 : List (List (Nat × MonthWork))
  venue : HiringVenue
  activeSellerOrUsePermitWithNumber : Bool
  validStateEmployerNumber : Bool
  prescribedSubmissionWithOtherRequiredData : Bool
  reportedGrowthThousandths : Option Nat
  received : Date
  departmentClosedEarlier : Bool
  priorRound : FirstRoundReservation
  aggregate2020AllocatedOrStillRequired : Nat
  reservedAheadInReceiptOrder : Nat
  deriving Repr, ToJson, FromJson
def qualifiedHiring (later : Bool) (p : HiringApplicant) :=
  let first := p.secondQuarter2019And2020
  let second := StateCreditLaw.comparable p.receiptsFor2021
  !p.combinedReportRequiredOrAuthorized &&
    if later then p.headCountPrecedingDecember31 ≤ 500 && second.1 > 0 && 5*second.2 ≤ 4*second.1
    else p.headCountPrecedingDecember31 ≤ 100 && first.1 > 0 && 2*first.2 ≤ first.1
def reservationFacts (later : Bool) (p : HiringApplicant) : ReservationQueue :=
  let filings := p.prescribedSubmissionWithOtherRequiredData && p.reportedGrowthThousandths.isSome && p.venue != .missing &&
    (!later || (p.validStateEmployerNumber && (p.venue != .sales || p.activeSellerOrUsePermitWithNumber)))
  let prior := priorRoundReduction p.priorRound
  let consistent := !later || (prior ≤ 100000 && prior ≤ p.aggregate2020AllocatedOrStillRequired &&
    p.aggregate2020AllocatedOrStillRequired ≤ 100000000)
  ⟨p.received,!p.departmentClosedEarlier,qualifiedHiring later p && filings && consistent,
    100000000-p.aggregate2020AllocatedOrStillRequired,p.reservedAheadInReceiptOrder,p.reportedGrowthThousandths.getD 0,prior⟩
structure HiringRequest where
  applicant : HiringApplicant
  becameAvailable : Option Date
  reallocationPoolAfterEarlierApplicants : Nat
  actualReservationDollars : Nat
  permitSuspendedRevokedCanceledOrClosedOn : Option Date
  departmentRevisedToIncomeOn : Option Date
  informationRequested : Option Date
  informationCompleted : Option Date
  evaluatedOn : Date
  clericalErrorOrApplicantRequest : Bool
  canceledOrReducedDollars : Nat
  emergencyRuleAdopted : Option Date
  deriving Repr, ToJson, FromJson
def waitingReservation (p : HiringRequest) :=
  let q := reservationFacts true p.applicant
  StateCreditLaw.initialWindow true q && q.received.valid && q.stillOpenAtReceipt && q.completeQualifiedRequest &&
    StateCreditLaw.requestFace true q > 0 &&
    q.earlierReservations == StateCreditLaw.shopPool true q &&
    p.becameAvailable.any (withinProgram ⟨2021,12,1⟩ ⟨2022,3,31⟩) &&
    paidByDate p.evaluatedOn p.becameAvailable && p.reallocationPoolAfterEarlierApplicants ≤ q.earlierReservations
def tentativeHiring (later : Bool) (p : HiringRequest) :=
  let q := reservationFacts later p.applicant
  if later && waitingReservation p then
    min (StateCreditLaw.requestFace true q) p.reallocationPoolAfterEarlierApplicants
  else ((StateCreditLaw.queue later q).map Prod.fst).getD 0
def missingHiringInfo (p : HiringRequest) :=
  p.informationRequested.any fun d =>
    let last := California.Statute.plusDays 15 d
    d.valid && p.evaluatedOn.valid && p.evaluatedOn.stamp > last.stamp &&
      !paidByDate last p.informationCompleted
def mayReviseHiring (p : HiringRequest) :=
  p.applicant.venue == .sales && qualifiedHiring true p.applicant &&
    paidByDate p.evaluatedOn p.permitSuspendedRevokedCanceledOrClosedOn && p.permitSuspendedRevokedCanceledOrClosedOn.any
    (withinProgram p.applicant.received ⟨2022,3,30⟩)
def revisedToIncome (p : HiringRequest) :=
  mayReviseHiring p && p.departmentRevisedToIncomeOn.any
    (withinProgram (p.permitSuspendedRevokedCanceledOrClosedOn.getD p.applicant.received) ⟨2022,3,30⟩) &&
    paidByDate p.evaluatedOn p.departmentRevisedToIncomeOn
def earnedHiring (later : Bool) (p : HiringRequest) : Option Nat := do
  let a := p.applicant
  guard (p.evaluatedOn.valid && a.received.valid && a.received.stamp ≤ p.evaluatedOn.stamp &&
    p.actualReservationDollars ≤ tentativeHiring later p && p.canceledOrReducedDollars ≤ p.actualReservationDollars)
  guard (!later || ([p.informationRequested,p.informationCompleted,p.permitSuspendedRevokedCanceledOrClosedOn,
    p.departmentRevisedToIncomeOn,p.becameAvailable].all fun d => d.isNone || d.any
      (withinProgram a.received p.evaluatedOn)))
  guard (!later || p.departmentRevisedToIncomeOn.isNone || revisedToIncome p)
  guard (!later || (!missingHiringInfo p || p.actualReservationDollars == 0 || p.canceledOrReducedDollars > 0))
  let actual ← workforceGrowth later a.monthlyQualifiedPayrollFromApril2020
  let q := {reservationFacts later a with fteGrowthThousandths := actual}
  return min (StateCreditLaw.requestFace later q) (p.actualReservationDollars-p.canceledOrReducedDollars)
def hiringEmergency (d : Option Date) :=
  regionalRow true "CDTFA may adopt and enforce necessary emergency regulations under Government Code §11340 ff. for up to two years." ++
    dueOn (d.any Date.valid) (Procedure.months (d.getD ⟨2020,1,1⟩) 24)
def hiringMoney (ok : Bool) (dollars : Nat) := regionalAmount ok (100*dollars)
def hiringRequestRows (src : String) (later : Bool) (p : HiringRequest) : Plan RegionalEffect :=
  let a := p.applicant
  let q := reservationFacts later a
  let pool := StateCreditLaw.shopPool later q
  let initial := StateCreditLaw.queue later q
  let reserved := tentativeHiring later p
  let applicable := StateCreditLaw.initialWindow later q && a.received.valid && !a.departmentClosedEarlier
  let prior := priorRoundReduction a.priorRound
  let sales := a.venue == .sales
  let rows := [
    regionalRow true (if later then "Use §§17053.71 and 23628 definitions." else "Use §§17053.72 and 23627 definitions."),
    regionalRow (qualifiedHiring later a) "Apply for tentative reservation on prescribed terms.",
    retailCriterion q.completeQualifiedRequest,
    seek (a.reportedGrowthThousandths.isNone || a.reportedGrowthThousandths != workforceGrowth later a.monthlyQualifiedPayrollFromApril2020)
       "Report qualified employee increase. Reconcile actual wages, periods and rounding.",
    retailCriterion (a.venue != .missing),
    regionalRow (applicable && q.completeQualifiedRequest && sales) "Sales election in lieu of income credit. Employer or successor cannot amend."]
  let numbers := [retailCriterion (!sales || a.activeSellerOrUsePermitWithNumber),retailCriterion a.validStateEmployerNumber]
  let process := [retailCriterion a.prescribedSubmissionWithOtherRequiredData,
    regionalRow applicable "Accept qualified applications during open period.",
    regionalRow (!applicable) "Initial window closed or not yet open.",
    regionalRow true "Department receipt time controls and cannot be reviewed administratively or judicially.",
    hiringMoney true pool,
    regionalRow initial.isSome "First come, first served. Deduct award from available pool." ++
      hiringMoney initial.isSome ((initial.map Prod.fst).getD 0),
    regionalRow true "Requested face before pool limit." ++ hiringMoney true (StateCreditLaw.requestFace later q)]
  let secondAmounts := [hiringMoney true (min 150000 q.fteGrowthThousandths),
    regionalRow (prior>0) "Deduct the applicable 2020 amount.",hiringMoney (a.priorRound matches .sales _) prior,
    hiringMoney (a.priorRound matches .income _) prior]
  let publish := [regionalRow applicable "Notify promptly. Allocation is tentative only." ++
      dueOn applicable (California.Statute.plusDays 30 a.received),
    regionalRow true "Periodically post aggregate reserved and remaining amounts online." ++
      hiringMoney initial.isSome (a.reservedAheadInReceiptOrder+(initial.map Prod.fst).getD 0) ++
      hiringMoney initial.isSome (pool-a.reservedAheadInReceiptOrder-(initial.map Prod.fst).getD 0)]
  let laterActions := [
    regionalRow (mayReviseHiring p) "Department could switch election to income tax by this day." ++
      dueOn (mayReviseHiring p) ⟨2022,3,30⟩ ++ regionalRow (revisedToIncome p) "Election switched.",
    dueOn (p.informationRequested.any Date.valid) (California.Statute.plusDays 15 (p.informationRequested.getD a.received)) ++
      regionalRow (missingHiringInfo p) "Department must cancel or reduce reservation.",
    regionalRow p.clericalErrorOrApplicantRequest "Department may reduce reservation.",
    regionalRow (waitingReservation p) "Make released reservations available to waiting qualified and converted employers.",
    regionalRow (waitingReservation p) "Reallocate in original receipt order." ++ hiringMoney (waitingReservation p) reserved]
  let ending := [regionalRow true "Share all applications and required administration data with FTB in agreed form despite §7056.",
    hiringEmergency p.emergencyRuleAdopted]
  ⟨src,rows ++ (if later then numbers else []) ++ process ++ (if later then secondAmounts else []) ++
    publish ++ (if later then laterActions else []) ++ ending⟩
def shopReservation (later : Bool) : HiringRequest :=
  let day : Date := if later then ⟨2021,11,1⟩ else ⟨2020,12,1⟩
  let payroll := List.replicate 3 [(1,MonthWork.hourly 176)] ++
    List.replicate (if later then 12 else 5) [(6,.hourly 176)]
  let prior := if later then FirstRoundReservation.sales 1200 else .absent
  let a : HiringApplicant := ⟨false,6,(800000,400000),.fiscal 900000 730000 710000,payroll,.sales,true,true,true,
    some 5000,day,false,prior,90000000,70000000⟩
  ⟨a,none,0,if later then 3800 else 5000,none,none,none,none,⟨2023,1,1⟩,false,0,none⟩
theorem hiring_rounds_count_actual_work :
    earnedHiring false (shopReservation false) = some 5000 ∧ earnedHiring true (shopReservation true) = some 3800 ∧
    missingHiringInfo {(shopReservation true) with informationRequested := some ⟨2021,11,1⟩, informationCompleted := some ⟨2021,11,16⟩} = false ∧
    missingHiringInfo {(shopReservation true) with informationRequested := some ⟨2021,11,1⟩, informationCompleted := some ⟨2021,11,17⟩} = true := by decide +kernel
end TaxLaw.StateProcedureLaw
