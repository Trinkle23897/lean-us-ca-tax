import TaxLaw.HsaTrustAndCare
import TaxLaw.ExemptionComponents

namespace TaxLaw.IncomeDeductionsLaw
open Lean CodeConstructionLaw

open California (Date)

-- Counts are official determinations, aggregated per household. Totals
-- in the three numerical tests exclude previously uninsured participants.
structure MsaCensus where
  earlierCutoffDetermination : Option Nat := none
  participatingYear : Option Nat := none
  firstParticipationThroughEligibleEmployer : Bool := false
  cutoffCoverage : Date := ⟨2007,12,31⟩
  employerOffer : Date := ⟨2007,12,31⟩
  enrollmentMonth : Nat := 0
  selfEmployed : Bool := false
  employerContributedBeforeOrAtCutoff : Bool := false
  eligibleEmployees : Nat := 0
  deductibleContributorsAtLeast100 : Nat := 0
  secretaryReopened : Bool := false
  coveredInReopening : Bool := false
  employerOfferedInReopening : Bool := false
  censusYear : Nat := 2007
  april301997 : Nat := 0
  june301997 : Nat := 0
  returnsApril15 : Nat := 0
  laterEstimated : Nat := 0
  openedBeforeJuly : Nat := 0
  uninsuredSixMonths : Nat := 0
  reportingFailures : Nat := 0
  deriving Repr, ToJson, FromJson

namespace MsaCensus
def historical (n : Nat) := [1998,1999,2001,2002,2004,2005,2006].contains n
def cutoff (x : MsaCensus) := min 2007 (x.earlierCutoffDetermination.getD 2007)
def early (x : MsaCensus) := x.cutoff==1997 && x.april301997>375000
def lateEnrollment (x : MsaCensus) :=
  !x.selfEmployed && x.enrollmentMonth≥(if x.early then 9 else 10) && x.enrollmentMonth≤12

def deadline (x : MsaCensus) : Date :=
  if x.cutoff≥2007 || x.lateEnrollment then ⟨x.cutoff,12,31⟩
  else ⟨x.cutoff,(if x.selfEmployed then 11 else 10)-(if x.early then 1 else 0),1⟩

def meetsShare (x : MsaCensus) :=
  x.eligibleEmployees>0 && x.deductibleContributorsAtLeast100≤x.eligibleEmployees &&
    5*x.deductibleContributorsAtLeast100≥x.eligibleEmployees

def offered (x : MsaCensus) :=
  x.cutoff==2007 || (x.employerOffer.valid && x.employerOffer.stamp≤x.deadline.stamp) ||
    (x.secretaryReopened && x.employerOfferedInReopening)

def participatingEmployer (x : MsaCensus) :=
  x.offered && (x.employerContributedBeforeOrAtCutoff || x.meetsShare)

def earlyHolder (x : MsaCensus) :=
  x.participatingYear.any fun y =>
    y<x.cutoff || (y==x.cutoff &&
      (y==2007 || (x.cutoffCoverage.valid && x.cutoffCoverage.stamp≤x.deadline.stamp)))

def admission (x : MsaCensus) :=
  x.earlyHolder || (x.firstParticipationThroughEligibleEmployer && x.participatingEmployer) ||
   (x.secretaryReopened && x.coveredInReopening)

def censusReturns (x : MsaCensus) := x.returnsApril15+x.laterEstimated
def weighted (x : MsaCensus) := 9*x.censusReturns+25*x.openedBeforeJuly

def lines (x : MsaCensus) : List EstimateLine :=
  let y := x.censusYear
  let old := x.cutoff<2007
  let first := y==1997
  let later := historical y
  let special := x.april301997>375000 || x.june301997>525000
  let testA := later && x.censusReturns>(if y==1998 then 600000 else 750000)
  let testB := later && x.weighted>7500000
  let reopened := old && x.secretaryReopened
  let report := first || later
  let t := metTest
  let cutoffDate := quarterDate old x.deadline
  let penalty := baseLine report (min 5000 (25*x.reportingFailures))
  [t x.admission,t x.earlyHolder,t (x.firstParticipationThroughEligibleEmployer && x.participatingEmployer),
   numbers true x.cutoff,numbers (!old) 2007,numbers old x.cutoff,t x.admission,
   numbers x.participatingYear.isSome (x.participatingYear.getD 0),cutoffDate,
   t (old && x.cutoffCoverage.valid && x.cutoffCoverage.stamp≤x.deadline.stamp),t (old && x.offered),
   cutoffDate,quarterDate (old && !x.selfEmployed && !x.lateEnrollment) x.deadline,
   quarterDate (old && x.lateEnrollment) x.deadline,quarterDate (old && x.selfEmployed) x.deadline,
   t x.early,quarterDate (x.early && !x.lateEnrollment) x.deadline,t (x.early && x.lateEnrollment),
   t x.participatingEmployer,t x.employerContributedBeforeOrAtCutoff,t x.meetsShare,t reopened,
   t (reopened && x.coveredInReopening),t (reopened && x.employerOfferedInReopening && x.participatingEmployer),
   t (y==1998 && x.censusReturns≤750000),t (first && special),
   numbers (first && x.april301997>375000) x.april301997,numbers (first && x.june301997>525000) x.june301997,
   t testA,numbers later x.returnsApril15,numbers later x.laterEstimated,numbers testA x.censusReturns,
   t testB,rateAtRow later (9*x.censusReturns) 10,rateAtRow later (5*x.openedBeforeJuly) 2,
   rateAtRow testB x.weighted 10,t (y==2000 || y==2003),numbers report x.uninsuredSixMonths,
   numbers (report && x.uninsuredSixMonths>0) 6,quarterDate report ⟨y,8,1⟩,
   numbers report (x.openedBeforeJuly+x.uninsuredSixMonths),taxLine report "Report account holders as prescribed.",
   numbers report x.uninsuredSixMonths,quarterDate first ⟨1997,6,1⟩,penalty,baseLine report 25,penalty,
   taxLine report "Count married holders as one where practicable.",quarterDate report ⟨y,10,1⟩]
end MsaCensus

theorem one_fifth_of_employees (x : MsaCensus) (n : Nat) (h : n>0) :
    ({x with eligibleEmployees:=5*n,deductibleContributorsAtLeast100:=n} : MsaCensus).meetsShare ∧
    ¬({x with eligibleEmployees:=5*n+1,deductibleContributorsAtLeast100:=n} : MsaCensus).meetsShare := by
  simp [MsaCensus.meetsShare]; omega

end TaxLaw.IncomeDeductionsLaw
