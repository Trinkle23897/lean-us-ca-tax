import TaxLaw.IncomeDisbursements
namespace TaxLaw.TaxableYear
open SourceReading Procedure Merchants Lean
inductive Payout where
 | tax | administration | funeral | lastIllness | allowance | wages11402 | other | distribution
 deriving Repr,ToJson,FromJson,DecidableEq
structure Outgoing where
  kind : Payout
  paidBeforeDischarge : Nat
  deriving Repr,ToJson,FromJson
def exposedAmount (p : Outgoing) :=
 if p.kind == .other || p.kind == .distribution then p.paidBeforeDischarge else 0
structure Fiduciary where
  gaveFTBNotice : Bool
  gaveIRSNotice : Bool
  unpaidStateIncomeTax : Nat
  interest : Nat
  penaltiesDecedent : Nat
  penaltiesNotDecedent : Nat
  outgoing : List Outgoing
  properEstateIncomeReturnEach : Date
  fiduciaryRequestedBoth : Date
  federalExceptionCef : Bool
  stateSubsequentWrittenWaiver : Bool
  currentExecutorDutiesSameFilingTimesAndAmountsVerifiedNoOtherExceptions : Bool
  deriving Repr, ToJson, FromJson
def limitCA (f : Fiduciary) :=
 min (f.unpaidStateIncomeTax + f.interest + f.penaltiesNotDecedent) (f.outgoing.map exposedAmount).sum
theorem no_inherited_penalty (x : Fiduciary) (p : Nat) :
    limitCA {x with penaltiesDecedent:=p} = limitCA x := rfl
theorem funeral_safe (x : Fiduciary) (n : Nat) :
    limitCA {x with outgoing:=⟨.funeral,n⟩::x.outgoing} = limitCA x := by
  simp [limitCA,exposedAmount]
def deadline (x : Fiduciary) := months x.fiduciaryRequestedBoth 18
def federalOuter (x : Fiduciary) : Option Date :=
 let ordinary := months x.properEstateIncomeReturnEach 36
 if x.federalExceptionCef then none else some (if ordinary.stamp < (deadline x).stamp then ordinary else deadline x)
def stateOuter (x : Fiduciary) : Option Date :=
 if x.stateSubsequentWrittenWaiver then none else some (deadline x)
def acting : Article "CA:19512" :=
  ⟨onFacts (fun x : Fiduciary => (true,x.gaveFTBNotice))⟩
def personalPayment : Article "CA:19516" := ⟨onFacts limitCA⟩
def expeditedNotice : Article "CA:19517" :=
  ⟨direct (fun x : Fiduciary => x.properEstateIncomeReturnEach.stamp < x.fiduciaryRequestedBoth.stamp) stateOuter⟩
structure Authority where
  caStateDuties : Bool
  caRightsViaNotice : Bool
  federalStatusFrom6903Notice : Bool
  personalLiability19516 : Nat
  nominalUS6501dAssessment : Option Date
  nominalCA19517ProposedNotice : Option Date
  deriving Repr,ToJson,DecidableEq
def personalExposure (f : Fiduciary) : Except String Authority := do
 if !f.fiduciaryRequestedBoth.valid2025 || !f.currentExecutorDutiesSameFilingTimesAndAmountsVerifiedNoOtherExceptions ||
    !f.properEstateIncomeReturnEach.valid || !earlier f.properEstateIncomeReturnEach f.fiduciaryRequestedBoth ||
    earlier (months f.properEstateIncomeReturnEach 36) f.fiduciaryRequestedBoth then
    throw "Verify open limitations, priority, executor, interest, unpaid claims and valid written requests for estate income tax."
 return ⟨true,f.gaveFTBNotice,f.gaveIRSNotice,limitCA f,federalOuter f,stateOuter f⟩
def executor (kind : Payout) (n : Nat) : Fiduciary :=
  ⟨true,true,17000,618,2400,0,[⟨kind,n⟩],⟨2023,5,12⟩,⟨2025,6,9⟩,false,false,true⟩
end TaxLaw.TaxableYear
