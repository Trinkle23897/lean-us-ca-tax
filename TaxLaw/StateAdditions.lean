import TaxLaw.EstimateFees
namespace TaxLaw.Additions
open SourceReading Procedure Merchants Lean
open Payments
def filePenalty : Article "CA:19131" :=
  ⟨onFacts (fun p : Nat × Payment => (ordinaryLate false true p.1 p.2).filingCents)⟩
def payPenalty : Article "CA:19132" :=
  ⟨onFacts (fun p : Nat × Payment => (ordinaryLate false true p.1 p.2).incrementalPaymentCents)⟩
structure Petition where
  taxYear : Nat
  individualRequestedOneTimelinessPenalty : Bool
  previouslyRequired : Bool
  received19132_5 : Bool
  filedAllRequiredToDate : Bool
  paidAllOthers : Bool
  payingAllOthersByCurrentPlans : Bool
def abatement : Article "CA:19132.5" := ⟨onFacts (fun p : Petition =>
  once p.taxYear p.individualRequestedOneTimelinessPenalty p.previouslyRequired p.received19132_5
    p.filedAllRequiredToDate p.paidAllOthers p.payingAllOthersByCurrentPlans)⟩
def quarterlyState : Article "CA:19136" :=
  ⟨onFacts (fun x : Nat × Nat × List SALT.Deposit => estimate .california x.1 x.2.1 x.2.2)⟩
def portions : Article "CA:19136.1" :=
  ⟨direct (fun p : Nat × Nat => p.1 ≥ 2010) (fun p => installments .california p.2)⟩
def requiredHere : Article "CA:19136.3" :=
  ⟨onFacts (fun x : Bool × Int × Nat × Deposits => safeCents .california x.1 x.2.1 x.2.2.1 x.2.2.2)⟩
def ancient : Article "CA:19136.2" :=
  ⟨direct (fun startingYear : Nat => startingYear == 1998) (fun _ => "6654(d)(1)(C)(i) inapplicable")⟩
structure Conflict where
  year : Nat
  installmentBeforeReturnDeadline : Bool
  ordinaryShortfall : Nat
  causedUnderExactStatutoryTest : Nat
def free (r : Conflict) := min r.ordinaryShortfall r.causedUnderExactStatutoryTest
def foreignStateCredit : Article "CA:19136.5" :=
  ⟨direct (fun q : Conflict => q.year ≥ 1993) free⟩
def agencyError : Article "CA:19136.7" := ⟨onFacts free⟩
def reliefAct (yr : Nat) := direct (fun x : Conflict => x.year == yr && x.installmentBeforeReturnDeadline) free
def relief05 : Article "CA:19136.12" := ⟨reliefAct 2005⟩
def relief07 : Article "CA:19136.13" := ⟨reliefAct 2007⟩
structure Returned where
  dishonored : Bool
  tenderGoodFaith : Bool
  reasonableBelief : Bool
  dollars : Nat
  deriving Repr,ToJson,FromJson
def instrument (x : Returned) :=
  if !x.dishonored || (x.tenderGoodFaith && x.reasonableBelief) then 0
  else if x.dollars<1250 then 100*min 25 x.dollars else 2*x.dollars
def dishonor : Article "US:6657" := ⟨onFacts instrument⟩
def dishonorHere : Article "CA:19134" := ⟨onFacts instrument⟩
theorem returned_limit (x : Returned) : instrument x ≤ 100*x.dollars := by unfold instrument; split <;> (try split) <;> omega
def failureAfterDemand : Article "CA:19133" :=
  ⟨direct (fun q : Bool × Bool × Nat => q.1 && !q.2.1) (fun q => 25*q.2.2)⟩
structure Suspended where
  foreignUnqualifiedOrForfeitedOrDomesticSuspendedLLCOrCorp : Bool
  doingBusinessInCalifornia : Bool
  requiredUnfiledSixtyDaysAfterFTBDemand : Bool
  reasonableWithoutNeglect : Bool
def disregarded : Article "CA:19135" :=
  ⟨direct (fun q : Suspended => q.foreignUnqualifiedOrForfeitedOrDomesticSuspendedLLCOrCorp &&
    q.doingBusinessInCalifornia && q.requiredUnfiledSixtyDaysAfterFTBDemand && !q.reasonableWithoutNeglect)
    (fun _ => 2000)⟩
end TaxLaw.Additions
