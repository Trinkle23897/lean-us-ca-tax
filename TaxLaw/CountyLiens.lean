import TaxLaw.DeferredHousehold
namespace TaxLaw.CountyDeferral
open SourceReading Procedure Merchants Lean
def ratePercent (priorPMIAYieldBP : Nat) :=
 max 7 ((priorPMIAYieldBP+200+50)/100)
def accrualCents (balance yieldBP days daysInYear : Nat) :=
 balance * ratePercent yieldBP * days / (100*daysInYear)
def payOldest : List Nat → Nat → List Nat
 | [], _ => []
 | a::rest, n => (a-n)::payOldest rest (n-a)
theorem balance_conserved (debts : List Nat) (paid : Nat) :
 (payOldest debts paid).sum=debts.sum-paid := by
 induction debts generalizing paid with
 | nil => simp [payOldest]
 | cons a r ih => simp only [payOldest,List.sum_cons,ih];omega
def maturity (death nextYearClaimForSameResidenceAccepted noLongerOwns
  noLongerResides insufficientEquity refinanceDropAtLeastFive erroneousEligibility : Bool)
  (day nextEnd : Date) : Option Date :=
 if noLongerOwns || noLongerResides || insufficientEquity || refinanceDropAtLeastFive || erroneousEligibility
 then some day
 else if death && !nextYearClaimForSameResidenceAccepted then some nextEnd else none
theorem successor_claim (a b : Date) :
 maturity true true false false false false false a b=none ∧
 maturity true false false false false false false a b=some b := by simp [maturity]
structure Impound where
 priorAccount : Bool
 furnishedEvidence : Bool
 compelledByFederalOrGovernmentCredit : Bool
 impairsExpressAgreement : Bool
 evidenceDay : Date
 unusedPriorCents : Nat
def lender (x : Impound) :=
 (x.priorAccount, x.furnishedEvidence && !x.compelledByFederalOrGovernmentCredit && !x.impairsExpressAgreement,
 if x.furnishedEvidence then some (x.unusedPriorCents,California.Statute.plusDays 30 x.evidenceDay) else none,
 x.furnishedEvidence)
def record_20813 : Article "CA:20813" :=
  ⟨onFacts (fun q : Bool × Bool =>
    let (received,ownershipChangedLater) := q
    (if received then some "Enter property description and owners, mark the assessment and forward lien for recording." else none,received && ownershipChangedLater))⟩
def adjustAnnually_20814 : Article "CA:20814" :=
  ⟨onFacts (fun q : List Nat × Nat × Nat × Nat =>
    let (inRecordingOrder,paid,accrued,subsequentlyDeferred) := q
    (payOldest inRecordingOrder paid).sum+accrued+subsequentlyDeferred)⟩
def releaseAndClearRolls_20815 : Article "CA:20815" :=
  ⟨onFacts (fun q : Bool × Bool × Nat =>
    let (paidInFull,discharged,recordingCost) := q
    if paidInFull || discharged then some recordingCost else none)⟩
def matures_20816 : Article "CA:20816" :=
  ⟨onFacts (fun q : Bool × Bool × Bool × Bool × Bool × Bool × Bool × Date × Date =>
    let (death,successor,otherOwnershipChange,left,lowEquity,refinanceDeclineAtLeastFive,error,today,endNext) := q
    maturity death successor otherOwnershipChange left lowEquity refinanceDeclineAtLeastFive error today endNext)⟩
def records_20817 : Article "CA:20817" :=
  ⟨onFacts (fun q : Bool × Bool × Bool =>
    let (recorded,identityDescriptionNumberAmount,protected408) := q
    !recorded || (identityDescriptionNumberAmount && protected408))⟩
def fee_20820 : Article "CA:20820" :=
  ⟨onFacts (fun q : Bool × Bool × Bool × Bool × Nat =>
    let (county,submission,complies54985,reservedForAdmin,amount) := q
    if county && submission && complies54985 && reservedForAdmin then amount else 0)⟩
def interest_20821 : Article "CA:20821" :=
  ⟨onFacts (fun q : Nat × Date × Date × Nat × Nat × Nat =>
    let (precedingBP,deferred,repaid,balance,chargeableDays,yearBasis) := q
    (ratePercent precedingBP,({deferred with day:=1} : Date),following repaid 1,if yearBasis>0 then some (accrualCents balance precedingBP chargeableDays yearBasis) else none))⟩
def fund_20822 : Article "CA:20822" :=
  ⟨onFacts (fun q : Bool × Bool × Bool =>
    let (participates,subvention,administration) := q
    (participates,subvention || administration))⟩
def lenderDuty_20823 : Article "CA:20823" :=
  ⟨onFacts lender⟩
def lateCharges_20824 : Article "CA:20824" :=
  ⟨onFacts (fun q : Bool × Bool × Nat × Nat =>
    let (timely,willfulFailure,charges,accompanying) := q
    (if timely && !willfulFailure then 0 else charges,!willfulFailure || accompanying≥charges))⟩
def returnExcess_20825 : Article "CA:20825" :=
  ⟨onFacts (fun q : Nat × Nat =>
    let (paid,lienDue) := q
    paid-lienDue)⟩
end TaxLaw.CountyDeferral
