import TaxLaw.AttachedAssets
namespace TaxLaw.Preparers
open SourceReading Procedure Merchants Lean
/-- One jurisdiction's statement causing decreased withholding.
    Credits are those under its own cross-references. -/
structure Withheld where
  causedDecreaseByCoveredStatement : Bool
  reasonableBasisThen : Bool
  imposed : Nat
  credits : Nat
  estimatedPayments : Nat
  grantedWaiver : Nat
def statementPenalty (x : Withheld) :=
  if !x.causedDecreaseByCoveredStatement || x.reasonableBasisThen then 0 else
    500 - (if x.imposed ≤ x.credits+x.estimatedPayments then x.grantedWaiver else 0)
def noBasis : Article "US:6682" := ⟨onFacts statementPenalty⟩
def stateStatement : Article "CA:19176" := ⟨onFacts statementPenalty⟩
theorem discretion (x : Withheld) (due : x.causedDecreaseByCoveredStatement)
    (notReasonable : x.reasonableBasisThen = false) (declined : x.grantedWaiver=0) :
    statementPenalty x = 500 := by simp [statementPenalty,due,notReasonable,declined]
def compensation : Article "CA:19175" :=
  ⟨direct (fun x : Bool × Bool × Nat × Nat => x.1 && !x.2.1)
    (fun (_missedExtended,_imposedUIC13052_5,dollars,highestRate17041Bps) =>
       ("Possible amount, in addition to 19183",(dollars*highestRate17041Bps+50)/100))⟩
structure Failure where
  dutyApplies : Bool
  willful : Bool
  causeEstablished : Bool
  occurs : Nat
def countCharge (mustBeWillful : Bool) (dollars : Nat) :=
  direct (fun x : Failure => x.dutyApplies && if mustBeWillful then x.willful else !x.causeEstablished)
     (fun x => dollars*x.occurs)
def statementsWillfullyFalseOrWithheld : Article "US:6690" := ⟨countCharge true 50⟩
def missingActuarial : Article "US:6692" := ⟨countCharge false 1000⟩
def willfulPublicRefusal : Article "US:6685" := ⟨countCharge true 5000⟩
def foreignSalesMissing : Article "US:6686" :=
 ⟨onFacts (fun p : Nat × Nat => min 25000 (100*p.1)+1000*p.2)⟩
def taxFavored (w : Nat × Nat × Nat) :=
  let (unexcusedReportOrFormFailures,overstatedBasisReports,unexcusedNoticeDays) := w
  50*(unexcusedReportOrFormFailures+unexcusedNoticeDays)+100*overstatedBasisReports
def accounts : Article "US:6693" := ⟨onFacts taxFavored⟩
def stateReports : Article "CA:19184" := ⟨onFacts (fun p : Nat × Nat => taxFavored (p.1,p.2,0))⟩
def changedForeign : Article "US:6689" :=
 ⟨direct (fun q : Bool × Nat × Nat => !q.1) (fun (_cause,monthsLate,deficiency) =>
   min 5 monthsLate * 5*deficiency)⟩
def treaty : Article "US:6712" :=
 ⟨onFacts (fun p : Nat × Bool × Bool × Nat =>
   let (failures6114,cCorp,goodFaithAndCause,waived) := p
   failures6114*(if cCorp then 10000 else 1000) - (if goodFaithAndCause then waived else 0))⟩
def benefits : Article "US:6720C" :=
 ⟨direct (fun p : Bool × Bool × Nat => p.1) (fun (_unexcused9501Failure,fraud,assistanceAfterTermination) =>
     if fraud then max 25000 (110*assistanceAfterTermination) else 25000)⟩
end TaxLaw.Preparers
