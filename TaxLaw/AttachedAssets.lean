import TaxLaw.ForeignFacts
namespace TaxLaw.Preparers
open SourceReading Procedure Merchants Lean
structure Holder where
  specifiedIndividualRequiredToFileIncomeTaxReturn : Bool
  marriedJoint : Bool
  qualifiesAbroad : Bool
  aggregateEnd : Nat
  aggregatePeakUnderReportingRules : Nat
  deriving Repr,ToJson,FromJson
def scale (p : Holder) := (if p.marriedJoint then 2 else 1)*(if p.qualifiesAbroad then 4 else 1)
def hasAssets (p : Holder) :=
  p.specifiedIndividualRequiredToFileIncomeTaxReturn &&
     (p.aggregateEnd>50000*scale p || p.aggregatePeakUnderReportingRules>75000*scale p)
theorem equal_limits (p : Holder) (a : p.aggregateEnd = 50000*scale p)
    (b : p.aggregatePeakUnderReportingRules = 75000*scale p) :
    hasAssets p = false := by simp [hasAssets,a,b]
def information : Article "US:6038D" :=
  ⟨direct (fun q : Holder × Continuing => hasAssets q.1) (fun q => ("File 8938",ordinaryForeign q.2))⟩
inductive Report where
  | foreignOwnedCorporation | financialAssets
def stateInterest : Article "CA:19141.5" :=
  ⟨onFacts (fun a : Report × Continuing =>
    match a.1 with
    | .foreignOwnedCorporation => computed 10000 none a.2
    | .financialAssets => ordinaryForeign a.2)⟩
structure AttachedAssets where
  holder : Holder
  failedWithIRS : Continuing
  failedWithFTB : Continuing
  stateRequirementIndependentlyConfirmed : Option Bool
  deriving Repr,ToJson,FromJson
structure PersonalAbroad where
  endThresholdDollars : Nat
  anyTimeThresholdDollars : Nat
  federalDutyHere : Bool
  federalInformationPenalty : Nat
  caCopyPenaltyIfRequired : Option Nat
  deriving Repr,DecidableEq,ToJson
def statements (x : AttachedAssets) : Except String PersonalAbroad := do
  let h := x.holder
  if h.aggregatePeakUnderReportingRules<h.aggregateEnd || x.failedWithIRS.required != hasAssets h ||
    x.stateRequirementIndependentlyConfirmed.any (· != x.failedWithFTB.required) then
    throw "Check 8938 duty, holdings valued including assets reported elsewhere, no §6038D(e) presumption. Verify state copy rules separately."
  return ⟨50000*scale h,75000*scale h,hasAssets h,ordinaryForeign x.failedWithIRS,
    x.stateRequirementIndependentlyConfirmed.map (fun _ => ordinaryForeign x.failedWithFTB)⟩
def interests (peak abroadDays : Nat) (abroad : Bool) : AttachedAssets :=
  let h := Holder.mk true true abroad 100000 peak
  let notice := Continuing.mk (hasAssets h) true true (some abroadDays)
  ⟨h,notice,⟨false,false,false,none⟩,none⟩
structure Trust where
  owner6048b : Bool
  grossDetermined : Nat
  notice : Continuing
  alreadyChargedCents : Nat
  deriving Repr,ToJson,FromJson
def maxTrust (x : Trust) :=
  let n := x.grossDetermined
  let raw := max 1000000 (n*(if x.owner6048b then 5 else 35))+periods x.notice*1000000
  if active x.notice then min (100*n) raw else 0
theorem trust_bound (x : Trust) : maxTrust x ≤ 100*x.grossDetermined := by
  by_cases h : active x.notice <;> simp [maxTrust,h]
  exact Nat.min_le_left ..
def beneficiaries : Article "US:6677" :=
  ⟨onFacts (fun x : Trust => (maxTrust x,x.alreadyChargedCents-100*x.grossDetermined))⟩
end TaxLaw.Preparers
