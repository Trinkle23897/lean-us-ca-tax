import TaxLaw.HeldDeposit
namespace TaxLaw.Remedy
open SourceReading Procedure Merchants Lean
def retained : Article "CA:19002" :=
  ⟨direct (fun r : Bool × Nat × Nat => r.1) (fun r => (r.2.1,r.2.2))⟩
def stateEnd : Article "CA:19057" := ⟨onFacts (fun r : Examination => initialEnd false r none)⟩
def stateMissing : Article "CA:19058" := ⟨onFacts (years false)⟩
def linked : Article "CA:19065" :=
  ⟨onFacts (fun r : Examination × Date => initialEnd false r.1 (some r.2))⟩
def stateEarly : Article "CA:19066" :=
  ⟨onFacts (fun actualAndStatutory : Date × Date => laterDate actualAndStatutory.1 actualAndStatutory.2)⟩
structure Written where
  writtenBeforeExpiration : Bool
  currentLimit : Date
  agreed : Date
  consentRequested : Date
def extraState : Article "CA:19067" := ⟨onFacts (fun x : Written =>
  (if x.writtenBeforeExpiration then laterDate x.agreed x.currentLimit else x.currentLimit,
   x.consentRequested.year > 2000))⟩
def absentState : Article "CA:19087" :=
  ⟨direct (fun x : Examination => x.actual.isNone || x.fraudWithIntent) (fun _ => Expiry.noGeneralLimit)⟩
def yearDebt : Article "CA:19255" :=
  ⟨onFacts (fun d => (recoverClocks d).map (·.californiaTaxYear))⟩
def stateLimit : Article "CA:19306" :=
  ⟨onFacts (fun x : Claims × Date => stateClaimEnd x.1 x.2)⟩
def implicitClaim (q : Claims) (excessWithheldOrEstimatedCents : Nat) :=
  q.returnFiled.any (fun d => d.stamp ≤ (months q.unextendedDue 48).stamp) &&
    excessWithheldOrEstimatedCents > 100
theorem one_dollar (q : Claims) : implicitClaim q 100 = false := by simp [implicitClaim]
def deemedClaim : Article "CA:19307" :=
  ⟨onFacts (fun x : Claims × Nat => (implicitClaim x.1 x.2,x.1.returnFiled.isNone))⟩
structure Incapacity where
  coveredPeriodIndividual : Bool
  medicallyUnable : Bool
  terminal : Bool
  expectedYear : Bool
  proofSufficient : Bool
  agentAuthorized : Bool
def disability : Article "CA:19316" := ⟨direct Incapacity.coveredPeriodIndividual (fun x =>
  medicalPause false x.medicallyUnable x.terminal false x.expectedYear x.proofSufficient x.agentAuthorized)⟩
def interestState : Article "CA:19340" := ⟨direct validIssue (payoff false)⟩
def quickState : Article "CA:19341" := ⟨direct validIssue (refundDays false)⟩
def recourse : Article "CA:19382" := ⟨onFacts (suit false)⟩
def stateSuitLimit : Article "CA:19384" := ⟨onFacts caSuitEnd⟩
def silentClaim : Article "CA:19385" :=
  ⟨direct (fun q : RefundSuit => q.caNotice.isNone) (fun q => (suit false q).mayStartOnFacts)⟩
end TaxLaw.Remedy
