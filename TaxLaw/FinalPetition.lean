import TaxLaw.WrittenProtest
namespace TaxLaw.Disputes
open SourceReading Procedure Merchants Lean
structure Contested where
  stateFinalDetermination : Date
  timelyRehearingRequestedByEither : Bool
  subsequentOpinion : Option Date
def finalWhen (c : Contested) :=
  (if c.timelyRehearingRequestedByEither then c.subsequentOpinion
   else some c.stateFinalDetermination).map (days 30)
def reconsider : Article "CA:19048" := ⟨onFacts finalWhen⟩
def ignoreNPA : Article "CA:19042" :=
  ⟨direct (fun q : Timing => q.route==.caNPA && q.timely != some true)
    (fun q => ("Final when period expires without timely protest",q.bySpecifiedOrLaw))⟩
def hearing : Article "CA:19044" :=
  ⟨direct (fun x : Bool × Bool => x.1) (fun (_protest,requestsOral) => (true,requestsOral))⟩
def forwardAppeal : Article "CA:19046" :=
  ⟨direct (fun byOriginalBoardProcedure : Bool => byOriginalBoardProcedure)
    (fun _ => ("Text specifies two copies and one forwarded to FTB. Check successor OTA procedure.",2,1))⟩
def bothParties : Article "CA:19047" :=
  ⟨direct (fun determinationMade : Bool => determinationMade)
    (fun _ => "Forthwith advise taxpayer and FTB including reasons.")⟩
def payDateCA : Article "CA:19049" :=
  ⟨direct (fun q : Bool × Date => q.1) (fun (_deficiencyFinal,demand) => days 15 demand)⟩
def decideLarger : Article "US:6214" :=
  ⟨onFacts (fun smallCaseAndClaimByHearingOrRehearing : Bool × Bool =>
     !smallCaseAndClaimByHearingOrRehearing.1 && smallCaseAndClaimByHearingOrRehearing.2)⟩
def decidedUS : Article "US:6215" :=
  ⟨direct (fun q : Bool × Nat × Nat => q.1) (fun (_finalPetition,claimed,redetermined) =>
     (redetermined,claimed-redetermined))⟩
def insolvencyReference : Article "US:6216" :=
  ⟨direct (fun receiver : Bool => receiver) (fun _ => "Subchapter B of Chapter 70.")⟩
def preventsOrdinary (stillOpen filedCourt stillPending : Bool) :=
  stillOpen || (filedCourt && stillPending)
theorem suspension (openWindow : Bool) : preventsOrdinary openWindow true true = true := by
  simp [preventsOrdinary]
theorem until_opinion (c : Contested) (r : c.timelyRehearingRequestedByEither) (o : c.subsequentOpinion=none) :
    finalWhen c = none := by simp [finalWhen,r,o]
def depositPaid (specifiedInWriting usedForFinalLiability : Bool) := specifiedInWriting || usedForFinalLiability
def treatedAsPayment : Article "CA:19041.5" := ⟨onFacts (fun q : Bool × Bool => depositPaid q.1 q.2)⟩
theorem suspending_interest_alone : depositPaid false false = false := rfl
end TaxLaw.Disputes
