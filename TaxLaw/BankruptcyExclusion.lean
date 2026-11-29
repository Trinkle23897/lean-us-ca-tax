import TaxLaw.PreparerDuties
namespace TaxLaw.Preparers
open SourceReading Procedure Merchants Lean
structure Bankrupt where
  casePendingDuringFailure : Bool
  heldForAuthorityFromOthers : Bool
  estateTaxIncurredWithCourtInsufficientFundsOrder : Bool
  debtorTaxIncurred : Option Date
  petition : Date
  earlierReliefOrInvoluntaryTrustee : Date
  filingDueWithExtensions : Date
  chargeDate : Date
  deriving Repr,FromJson,ToJson
def barred (x : Bankrupt) := x.casePendingDuringFailure && !x.heldForAuthorityFromOthers &&
  (x.estateTaxIncurredWithCourtInsufficientFundsOrder ||
    (x.debtorTaxIncurred.any (fun d => d.stamp < x.earlierReliefOrInvoluntaryTrustee.stamp) &&
     (x.petition.stamp < x.filingDueWithExtensions.stamp || x.chargeDate.stamp ≥ x.petition.stamp)))
def bankruptcy (us : Bool) := direct
  (fun x : Nat × Bool × Bankrupt =>
    x.2.1 && (if us then [6651,6654,6655] else [19132,19136,19142]).contains x.1)
  (fun (_penalty,_failureToPay,facts) => barred facts)
def federalRelief : Article "US:6658" := ⟨bankruptcy true⟩
def stateRelief : Article "CA:19161" := ⟨bankruptcy false⟩
theorem not_other_taxes (x : Bankrupt) (a : x.heldForAuthorityFromOthers) : barred x = false := by
  simp [barred,a]
def stamps : Article "US:6653" :=
  ⟨direct (fun x : Bool × Nat => x.1) (fun (_willfulStampUnderpaymentOrAttempt,dollars) => 50*dollars)⟩
def newAccount (year : Nat) (ineligibleElection fraud neglect : Bool) :=
  if year < 2026 || !ineligibleElection then 0 else if fraud then 1000 else if neglect then 500 else 0
def child : Article "US:6659" :=
  ⟨onFacts (fun q : Nat × Bool × Bool × Bool => newAccount q.1 q.2.1 q.2.2.1 q.2.2.2)⟩
theorem not_prior (a b c : Bool) : newAccount 2025 a b c = 0 := by simp [newAccount]
structure Excess where
  requested : Nat
  allowable : Nat
  partIIOverlap : Nat
  portionHasReasonableCause : Bool
  dueTo6662b6 : Bool
def incomeClaim (x : Excess) :=
  if x.portionHasReasonableCause && !x.dueTo6662b6 then 0 else 20*(x.requested-x.allowable-x.partIIOverlap)
def excessiveClaim : Article "US:6676" := ⟨onFacts incomeClaim⟩
def excessiveFuel : Article "US:6675" :=
  ⟨direct (fun x : Excess => x.requested>x.allowable && !x.portionHasReasonableCause)
      (fun x => max 10 (2*(x.requested-x.allowable)))⟩
theorem claim_part_ii (x : Excess) (allCharged : x.partIIOverlap = x.requested-x.allowable) :
    incomeClaim x = 0 := by simp [incomeClaim,allCharged]
end TaxLaw.Preparers
