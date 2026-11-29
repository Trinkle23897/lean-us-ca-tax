import TaxLaw.ReportingCharges
namespace TaxLaw.Preparers
open SourceReading Procedure Merchants Lean
def chapterLevy : Article "US:6684" :=
  ⟨direct (fun x : Bool × Bool × Bool × Bool × Nat =>
    let (cause,prior42,willful,flagrant,_) := x
    !cause && (prior42 || (willful && flagrant)))
    (fun x => x.2.2.2.2)⟩
def details : Article "US:6704" :=
  ⟨direct (fun x : Bool × Bool × Bool × Nat =>
    let (cause,priorPenalizedOrBefore1983,allReasonableEfforts,_) := x
    !cause && !(priorPenalizedOrBefore1983 && allReasonableEfforts))
    (fun x => min 50000 (50*x.2.2.2))⟩
def brokers : Article "US:6705" := ⟨countCharge true 500⟩
def issueCharge (q : Nat × Option Nat) :=
  let (instrumentsAfterRelief,issuePriceDollarsIfUnexcusedFailure) := q
  5000*instrumentsAfterRelief+min 5000000 (issuePriceDollarsIfUnexcusedFailure.getD 0)
def originalDiscount : Article "US:6706" := ⟨onFacts issueCharge⟩
def discountCA : Article "CA:19181" := ⟨onFacts issueCharge⟩
def mortgage : Article "US:6709" :=
  ⟨onFacts (fun q : Nat × Nat × Nat × Nat =>
    let (verifiedMaterialNegligent,fraudulent,firstSentenceUnexcused,secondSentenceUnexcused) := q
    1000*verifiedMaterialNegligent+10000*fraudulent+200*firstSentenceUnexcused+min 2000 (200*secondSentenceUnexcused))⟩
def daily (affectedCost : Nat) := max 100000 (50*affectedCost)
def solicitation (ordinaryDays : Nat) (intentionalCostByDay : List Nat) :=
  100000*min 10 ordinaryDays+(intentionalCostByDay.map daily).sum
def donationRequests : Article "US:6710" :=
  ⟨onFacts (fun x : Nat × List Nat => solicitation x.1 x.2)⟩
def publicData : Article "US:6711" :=
  ⟨direct (fun q : Bool × Bool × Bool × List Nat =>
    let (exemptSeller,freeOrNominalFederalService,deliberateOmission,_) := q
    exemptSeller && freeOrNominalFederalService && deliberateOmission)
   (fun q => solicitation 0 q.2.2.2)⟩
theorem cap_separate (n : Nat) (costs : List Nat) :
    solicitation n costs - solicitation 0 costs ≤ 1000000 := by unfold solicitation; omega
def donatedCar : Article "US:6720" :=
  ⟨direct (fun q : Bool × Bool × Nat × Nat => q.1)
     (fun (_knowingFailure,sale170f12Aii,priceOrClaim,gross) =>
        max (37*priceOrClaim) (if sale170f12Aii then 100*gross else 500000))⟩
def charity : Article "CA:19182.5" :=
  ⟨direct (fun q : Nat × Bool × Nat => q.1≥1997 && !q.2.1)
     (fun (_year,_met6115,unexcusedContributionsOneEvent) => min 5000 (10*unexcusedContributionsOneEvent))⟩
end TaxLaw.Preparers
