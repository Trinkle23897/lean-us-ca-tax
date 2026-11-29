import TaxLaw.BusinessWinddown
namespace TaxLaw.Merchants
open Procedure SourceReading
structure Alternative where
  qualifies17053_49or23649PaidReimbursementOrUse : Bool
  prescribedFormProofAndTaxReturnCopy : Bool
  irrevocableWaiver : Bool
  earliestCouldClaim : Date
  claimOn : Date
  usableNow : Nat
  taxAfterCredits : Nat
  approved : Option Date
  fraud : Bool
def refundInstead : Article "CA:6902.2" :=
  ⟨direct (fun q : Alternative => q.qualifies17053_49or23649PaidReimbursementOrUse &&
     q.prescribedFormProofAndTaxReturnCopy && q.irrevocableWaiver && q.earliestCouldClaim.stamp ≤ q.claimOn.stamp)
    (fun q => (min q.usableNow q.taxAfterCredits,
      if q.fraud then none else q.approved.map fun d => months (quarterDue d) 36,
      "Irrevocably forgo equivalent credit. No interest. General Fund. Annual list to FTB. Erroneous refund recoverable."))⟩
structure Reservation where
  completeQualifyingApplication : Bool
  received : Date
  closedEarlier : Bool
  increaseMilliEmployees : Nat
  previouslyReservedDollars : Nat
def availableDollars (x : Reservation) :=
  min (min 100000 x.increaseMilliEmployees) (100000000-x.previouslyReservedDollars)
def earlyAllocation : Article "CA:6902.8" :=
  ⟨direct (fun x : Reservation => x.completeQualifyingApplication && !x.closedEarlier &&
    x.received.stamp ≥ 20201201 && x.received.stamp ≤ 20210115)
    (fun x => (availableDollars x, California.Statute.plusDays 30 x.received,
       "Tentative only. Department receipt ordering final. Employer election irrevocable."))⟩
structure Carry where
  qualifiedReservedAndElectedInsteadOfIncome : Bool
  firstSpecifiedOrSubsequentReturn : Bool
  due : Date
  filed : Date
  earnedLessUsed : Nat
  qualifiedTaxes : Nat
def lapsed (x : Carry) := x.due.stamp > 20260430 || x.filed.stamp > 20260430
def creditState (x : Carry) : Nat × Nat × Nat :=
  if lapsed x then (0,0,x.earnedLessUsed) else
    (min x.earnedLessUsed x.qualifiedTaxes,x.earnedLessUsed-x.qualifiedTaxes,0)
def earlyHiring : Article "CA:6902.7" :=
  ⟨direct (fun x => x.qualifiedReservedAndElectedInsteadOfIncome && x.firstSpecifiedOrSubsequentReturn &&
       x.due.stamp ≥ 20210430)
    (fun x => (creditState x,"Used, carry, lost without refund. No interest. §6961 errors. Share with FTB."))⟩
theorem no_old_hiring_refund (x : Carry) :
    (creditState x).1 + (creditState x).2.1 + (creditState x).2.2 = x.earnedLessUsed ∧
    (lapsed x → (creditState x).2.2 = x.earnedLessUsed) := by
  unfold creditState; split <;> grind
def smog : Article "CA:6909" :=
  ⟨onFacts (fun asOfAndUnencumberedDollars : Date × Nat =>
    (665261000,"General Fund to Smog Impact Fee Refund Account. Continuously appropriated to DMV.",
      if asOfAndUnencumberedDollars.1.stamp ≥ 20040630 then asOfAndUnencumberedDollars.2 else 0))⟩
end TaxLaw.Merchants
