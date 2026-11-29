import TaxLaw.DealerAdvance
import TaxLaw.Calamity
import TaxLaw.PropertyChecks
namespace TaxLaw.Parcel
open SourceReading Procedure Merchants Lean
def later (d e : Date) := if d.stamp < e.stamp then e else d
def following (m a n b : Nat) (d : Date) : Date :=
  let x : Date := ⟨d.year,m,a⟩
  let y : Date := ⟨d.year,n,b⟩
  if d.stamp < x.stamp then x else if d.stamp < y.stamp then y else ⟨d.year+1,m,a⟩
def nextPay := following 4 10 12 10
structure Damaged where
  governorEmergencyForCountyAndDisasterAnd170Ordinance : Bool
  ownerAcquiredNotAfterLastDisasterAndEligibleKind : Bool
  receivedOrEligibleHomeownersMostRecentLien : Bool
  lastDamaged : Date
  parcelFMVBefore : Nat
  parcelDamageDollars : Nat
  deriving Repr, ToJson, FromJson
def substantial (x : Damaged) :=
  if x.receivedOrEligibleHomeownersMostRecentLien then
     x.parcelDamageDollars ≥ 10000 || 10*x.parcelDamageDollars ≥ x.parcelFMVBefore
  else decide (5*x.parcelDamageDollars ≥ x.parcelFMVBefore)
def eligible194 (x : Damaged) :=
  x.governorEmergencyForCountyAndDisasterAnd170Ordinance && x.ownerAcquiredNotAfterLastDisasterAndEligibleKind &&
    x.parcelFMVBefore > 0 && substantial x
def substantialLoss : Article "CA:194" :=
  ⟨onFacts (fun x => (eligible194 x,nextPay x.lastDamaged))⟩
inductive Outcome where
  | pending | approved (sentCorrected : Date) | denied (printed postmarked : Date)
  deriving Repr, ToJson, FromJson
def dateFrom : Outcome → Option Date
  | .pending => none | .approved d => some d | .denied a b => some (later a b)
structure Deferral where
  throughImpound : Bool
  ownerTimelyClaim170OrOtherReassessment : Bool
  deferralWithAssessor : Option Date
  assessorFoundNotGoodFaithAfterReassessment : Bool
  decision : Outcome
  deriving Repr, ToJson, FromJson
def requested194 (x : Damaged) (q : Deferral) := eligible194 x &&
  q.deferralWithAssessor.any (fun d => d.stamp ≤ (nextPay x.lastDamaged).stamp)
def deferred (x : Damaged) (q : Deferral) :=
  requested194 x q && q.ownerTimelyClaim170OrOtherReassessment && !q.throughImpound
structure Next where
  substantialDamage : Bool
  regularSecuredDeferred : Bool
  noPenaltyOrInterestWhileDeferred : Bool
  ordinaryNext : Date
  nominalDue : Option Date
  penaltyOnDeferredNonpaymentBadFaith : Bool
  deriving ToJson, Repr, DecidableEq
def nextTerms (x : Damaged) (q : Deferral) : Next :=
  let regular := nextPay x.lastDamaged
  let delay := deferred x q
  let newDue := (dateFrom q.decision).map (fun day => later regular (California.Statute.plusDays 30 day))
  ⟨substantial x,delay,delay && !q.assessorFoundNotGoodFaithAfterReassessment,regular,
    if delay then newDue else some regular,delay && q.assessorFoundNotGoodFaithAfterReassessment⟩
def deferOnSecured : Article "CA:194.1" := ⟨onFacts (fun p : Damaged × Deferral => nextTerms p.1 p.2)⟩
def supplementalDelay : Article "CA:194.9" :=
  ⟨direct (fun x : Damaged × Deferral × Bool × Date × Date =>
    requested194 x.1 x.2.1 && x.2.2.1)
    (fun (_,_,_ordinanceCurrent75UnpaidNondelinquent,mailed,delinquent) =>
      later (monthEndAfter mailed 1) delinquent)⟩
theorem impound_blocks_delay (x : Damaged) (q : Deferral) (yes : q.throughImpound) :
    (nextTerms x q).regularSecuredDeferred = false ∧
     (nextTerms x q).nominalDue = some (nextPay x.lastDamaged) := by simp [nextTerms,deferred,yes]
theorem extends_only (x : Damaged) (q : Deferral) (d : Date) (h : (nextTerms x q).nominalDue = some d) :
    (nextPay x.lastDamaged).stamp ≤ d.stamp := by
  simp only [nextTerms] at h
  cases hp : dateFrom q.decision <;> simp [hp,later] at h <;> grind
def bothPostponed : Article "CA:195.1" :=
  ⟨direct (fun eligibleOrdinanceSecondGovernor : Bool × Date × Bool => eligibleOrdinanceSecondGovernor.1)
    (fun x => (nextPay x.2.1,x.2.2,"May include prior §194.1 deferral. State repayment only by proclamation."))⟩
def reportRegular : Article "CA:194.2" :=
  ⟨onFacts (fun lastInstallmentAndDeferred : Date × Nat =>
     (following 1 15 5 15 lastInstallmentAndDeferred.1,lastInstallmentAndDeferred.2))⟩
def reportSupplement : Article "CA:194.3" :=
  ⟨onFacts (fun afterInstallmentAndClaimsUnderOrdinance : Date × Nat =>
     (following 1 31 5 31 afterInstallmentAndClaimsUnderOrdinance.1,afterInstallmentAndClaimsUnderOrdinance.2))⟩
def advanceCash : Article "CA:194.4" :=
  ⟨onFacts (fun certifiedAmount : Date × Nat =>
     (California.Statute.plusDays 30 certifiedAmount.1,10,"Verify. Pay within working days after Finance certification received.",certifiedAmount.2))⟩
def recoup : Article "CA:194.5" :=
  ⟨onFacts (fun receivedAmount : Date × Nat => (following 4 30 12 31 receivedAmount.1,receivedAmount.2))⟩
def auditRight : Article "CA:194.8" :=
  ⟨onFacts (fun _ : Unit => "Controller may review and audit allocations and repayments")⟩
def procedureGuidance : Article "CA:195" :=
  ⟨onFacts (fun _ : Unit => "Department of Finance shall establish guidelines including county claims review")⟩
end TaxLaw.Parcel
