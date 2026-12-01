import TaxLaw.BusinessCreditEffects
import TaxLaw.PowerProject
import TaxLaw.Options

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw
open California (Date)

def creditPeriodContains (began : Date) (years : Nat) (day : Date) :=
  let stop := ISO.afterMonths began (12*years)
  began.valid && day.valid && stop.valid && began.stamp ≤ day.stamp && day.stamp < stop.stamp

structure TaxExemptFunding where
  proceedsUsed103 : Nat
  totalCapitalAdditions : Nat
  deriving Repr, ToJson, FromJson

def fundingKnown (f : TaxExemptFunding) := f.proceedsUsed103 == 0 || f.totalCapitalAdditions > 0
def fundedCredit (f : TaxExemptFunding) (n : Nat) :=
  n - min (DRD.ratio 15 100 n) (DRD.ratio f.proceedsUsed103 f.totalCapitalAdditions n)

theorem bond_reduction_cap (f : TaxExemptFunding) (n : Nat) :
    n - DRD.ratio 15 100 n ≤ fundedCredit f n ∧ fundedCredit f n ≤ n := by
  unfold fundedCredit
  omega

/-- One worker in one year. Amounts for underpaid periods only.
    Above-scale pay in distinct periods cannot offset underpayments. -/
structure WorkerCorrection where
  wageShortfall : Nat
  interestAtSpecialRate : Nat
  intentionalDisregard : Bool
  /-- Relief from this worker's applicable penalty. For intentional disregard
      §1.45-7(c)(6)(ii) requires a qualifying project labor agreement and
      payment of all required corrections by the date of the increased claim. -/
  penaltyReliefApplies : Bool
  paidToWorker : Nat
  paidPenalty : Nat
  daysAfterFinalDetermination : Option Nat
  deriving Repr, ToJson, FromJson

def workerDue (w : WorkerCorrection) :=
  if w.wageShortfall == 0 then 0 else
    (w.wageShortfall+w.interestAtSpecialRate)*(if w.intentionalDisregard then 3 else 1)
def workerPenalty (w : WorkerCorrection) :=
  if w.wageShortfall == 0 || w.penaltyReliefApplies then 0
  else if w.intentionalDisregard then 10000 else 5000
def wageMet (w : WorkerCorrection) :=
  w.wageShortfall == 0 ||
    (w.daysAfterFinalDetermination.getD 0 ≤ 180 && w.paidToWorker ≥ workerDue w &&
     w.paidPenalty ≥ workerPenalty w)

structure ApprenticeWork where
  nonexcludedHours : Nat
  qualifiedHoursAfterRatios : Nat
  headcountAndApprenticesByContractor : List (Nat × Nat)
  validRequestCoversShortfall : Bool
  refusedToComply : Bool
  denied : Bool
  unansweredBusinessDays : Nat
  unexcusedFailedHours : Nat
  intentionalDisregard : Bool
  paidPenalty : Nat
  /-- All otherwise penalized work qualifies for relief at the applicable
      rate, including §1.45-8(f)(2)(v) for intentional disregard. -/
  penaltyReliefApplies : Bool
  deriving Repr, ToJson, FromJson

def apprenticeRate (began : Date) := if began.year < 2023 then 1000 else if began.year == 2023 then 1250 else 1500
def qualifiedHours (began : Date) (a : ApprenticeWork) :=
  10000*a.qualifiedHoursAfterRatios ≥ apprenticeRate began * a.nonexcludedHours &&
    a.qualifiedHoursAfterRatios ≤ a.nonexcludedHours
def participation (a : ApprenticeWork) :=
  a.headcountAndApprenticesByContractor.all (fun p => p.1 < 4 || p.2 > 0)
def goodFaithException (a : ApprenticeWork) :=
  a.validRequestCoversShortfall && !a.refusedToComply && (a.denied || a.unansweredBusinessDays ≥ 5)
def apprenticePenalty (a : ApprenticeWork) :=
  if a.penaltyReliefApplies then 0
  else a.unexcusedFailedHours * if a.intentionalDisregard then 500 else 50
def apprenticeshipMet (began : Date) (a : ApprenticeWork) :=
  (qualifiedHours began a && participation a) || goodFaithException a ||
    a.penaltyReliefApplies ||
    (a.unexcusedFailedHours > 0 && a.paidPenalty ≥ apprenticePenalty a)

structure LaborCompliance where
  began : Date
  construction : List WorkerCorrection
  repairInApplicablePeriod : List WorkerCorrection
  training : ApprenticeWork
  recordsRatesAllContractorsAndReliefConfirmed : Bool
  deriving Repr, ToJson, FromJson

def beforeGuidance (p : LaborCompliance) := p.began.valid && p.began.stamp < 20230129
def repairMet (p : LaborCompliance) := p.recordsRatesAllContractorsAndReliefConfirmed &&
  p.repairInApplicablePeriod.all wageMet
def constructionPwa (p : LaborCompliance) := p.began.valid && p.recordsRatesAllContractorsAndReliefConfirmed &&
  p.construction.all wageMet && apprenticeshipMet p.began p.training
def fullPwa (p : LaborCompliance) := constructionPwa p && repairMet p
-- §48(a)(10)(A) and §48E(d)(3) deem the repair obligation satisfied
-- when property enters service. A later failure may trigger recapture.
def reviewInvestmentRepairs (p : LaborCompliance) (small : Bool) :=
  !small && !beforeGuidance p && constructionPwa p && !repairMet p
def repairEvenIfGrandfathered (p : LaborCompliance) :=
  repairMet p && (beforeGuidance p || constructionPwa p)
def pwaMultiplier (increased : Bool) : Nat := if increased then 5 else 1

def corrected (day : Nat) : WorkerCorrection := ⟨350,50,true,false,1200,10000,some day⟩
def recordedWork (day : Nat) : LaborCompliance :=
  let a := ApprenticeWork.mk 1000 150 [(5,1),(3,0)] false false false 0 0 false 0 false
  ⟨⟨2024,1,1⟩,[],[corrected day],a,true⟩

theorem late_correction_disqualifies (w : WorkerCorrection) (n : Nat) (late : n > 180)
    (owed : w.wageShortfall ≠ 0) : wageMet {w with daysAfterFinalDetermination := some n} = false := by
  have h : ¬n ≤ 180 := by omega
  simp [wageMet,h,owed]

theorem apprentice_hours_and_participation :
    fullPwa (recordedWork 180) = true ∧ fullPwa (recordedWork 181) = false ∧
    apprenticeshipMet ⟨2024,1,1⟩
      {(recordedWork 180).training with headcountAndApprenticesByContractor := [(4,0)]} = false ∧
    apprenticeshipMet ⟨2023,12,31⟩
      {(recordedWork 180).training with qualifiedHoursAfterRatios := 125} = true ∧
    apprenticeshipMet ⟨2024,1,1⟩
      {(recordedWork 180).training with qualifiedHoursAfterRatios := 125} = false := by decide +kernel

def countWhen (b : Bool) (n : Nat) := clause b False (CreditEffect.count n)
def rateWhen (b : Bool) (n : Nat) := clause b False (CreditEffect.rateBps n)
def requireReview (whenMissing : Bool) (s : String) := clause whenMissing False (CreditEffect.review s)

end TaxLaw.BusinessCreditsLaw
