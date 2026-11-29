import TaxLaw.ThirdPartyCharges
namespace TaxLaw.Preparers
open SourceReading Procedure Merchants Lean
inductive Duty where
  | copy | sign | identification | retain | information | check | diligence
  deriving Repr,DecidableEq,FromJson,ToJson
structure Failures where
  kind : Duty
  remainingViolationsThisYearAfterCauseOrBankExclusion : Nat
  deriving Repr,ToJson,FromJson
def fee (us : Bool) (x : Failures) : Option Nat :=
  let n := x.remainingViolationsThisYearAfterCauseOrBankExclusion
  if x.kind == .check then some (n*(if us then 650 else 250)) else
  if x.kind == .diligence then some (n*(if us then 650 else 500)) else
  if !us && (x.kind == .sign || x.kind == .information) then none else
    some (min (if us then 32500 else 25000) (n*(if us then 65 else 50)))
def dutyFees : Article "US:6695" := ⟨onFacts (fee true)⟩
def copyFees : Article "CA:19167" :=
  ⟨direct (fun x : Failures => x.kind != .check) (fee false)⟩
def registration (fundingMet first reasonable proofWithin90 : Bool) :=
  if !fundingMet || reasonable || (first && proofWithin90) then 0 else
    if first then 2500 else 5000
theorem repeat_registration (p : Bool) : registration true false false p = 5000 := by simp [registration]
def endorsement : Article "CA:19169" :=
  ⟨direct (fun p : Bool × Bool × Nat => p.1 && !p.2.1)
    (fun (_preparerOtherPayee,_fullBankDepositForTaxpayer,n) => fee false ⟨.check,n⟩)⟩
def returns : Article "CA:19170" :=
  ⟨onFacts (fun p : Nat × Nat => let (requiredPaperExcludingClientOptOut,excused) := p
    50*(requiredPaperExcludingClientOptOut-excused))⟩
def groupReturn : Article "CA:19171" :=
  ⟨direct (fun p : Nat × Bool × Bool × Bool => p.1≥2017 && !p.2.2.2)
    (fun (_,electingGroup,initialFailure,_) => (electingGroup,if initialFailure then 100 else 500))⟩
structure FeeComparison where
  federal : Option Nat
  state : Option Nat
  deriving Repr,ToJson,DecidableEq
def fees (x : Failures) : Except String FeeComparison :=
  .ok ⟨fee true x,fee false x⟩
def records (n : Nat) (kind : Duty) : Failures := ⟨kind,n⟩
end TaxLaw.Preparers
