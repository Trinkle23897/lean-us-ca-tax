import TaxLaw.WrittenProtest
namespace TaxLaw.Proceedings
open SourceReading Procedure Merchants Lean
abbrev days := California.Statute.plusDays
/-- Penalty clauses on conviction in the printed code only. None is
    an external custody rule, not an unlimited term. No stacking. -/
structure Printed where
  fineDollarsHere : Nat
  maximumMonthsForNaturalPerson : Option Nat
  costProvision : Bool
  deriving Repr,DecidableEq,ToJson
def stated (fine months : Nat) (costs : Bool := false) : Printed := ⟨fine,some months,costs⟩
def offense (fine months : Nat) (costs : Bool := false) :=
  direct (fun elementsEstablished : Bool => elementsEstablished) (fun _ => stated fine months costs)
inductive Failure where
  | returnOrInformation | estimated | tax | records | cashReport | none
  deriving Repr,DecidableEq,ToJson,FromJson
structure Exposed where
  obligatoryButMissed : Failure
  willful : Bool
  imposed6654Or6655 : Bool
  intentToEvade : Bool
  provenAffirmativeAttemptAndTaxDue : Bool
  repeatedAtLeastTwoYears : Bool
  providedFalseReturnInformation : Bool
  estimatedDelinquency : Nat
  coveredAssistance : Bool
  specifiedImpairment : Bool
  corporation : Bool
  deriving Repr,ToJson,FromJson
def lateUS (x : Exposed) :=
  x.willful && x.obligatoryButMissed != .none &&
   (x.obligatoryButMissed != .estimated || x.imposed6654Or6655)
def lateCA (x : Exposed) :=
  ((((x.obligatoryButMissed==.returnOrInformation && x.repeatedAtLeastTwoYears) ||
      x.providedFalseReturnInformation) && x.estimatedDelinquency≥15000) ||
   (x.willful && (x.obligatoryButMissed==.estimated || x.obligatoryButMissed==.tax)) || x.coveredAssistance)
def evasionUS (x : Exposed) := x.willful && x.intentToEvade && x.provenAffirmativeAttemptAndTaxDue
def evasionCA (x : Exposed) :=
  x.willful && x.intentToEvade && (x.obligatoryButMissed==.returnOrInformation || x.providedFalseReturnInformation)
def fine7203 (x : Exposed) :=
   stated (if x.corporation then 100000 else 25000) (if x.obligatoryButMissed==.cashReport then 60 else 12) true
def forCA (x : Exposed) : Nat × Option Printed :=
   (5000,if x.specifiedImpairment then none else some (stated 5000 12 true))
def deliberateNonpayment : Article "US:7203" := ⟨direct lateUS fine7203⟩
def attempt : Article "US:7201" :=
  ⟨direct evasionUS (fun x => stated (if x.corporation then 500000 else 100000) 60 true)⟩
def omissions : Article "CA:19701" := ⟨direct lateCA forCA⟩
def intent : Article "CA:19706" :=
  ⟨direct evasionCA (fun _ => (stated 20000 12 true,"State prison alternative outside county limit."))⟩
theorem distinct_estimate (x : Exposed) (e : x.obligatoryButMissed = .estimated)
    (w : x.willful) (n : x.imposed6654Or6655=false) :
   lateUS x=false ∧ lateCA x=true := by simp [lateUS,lateCA,w,e,n]
theorem limited_impairment (x : Exposed) (h : x.specifiedImpairment) :
    forCA x=(5000,none) := by simp [forCA,h]
structure Withholder where
  dutyAndFailureToCollectOrTruthfullyAccountAndPay : Bool
  willful : Bool
  duty18662Or18666WithholdOrRemitAndFailure : Bool
def responsible (x : Withholder) := x.dutyAndFailureToCollectOrTruthfullyAccountAndPay && x.willful
def responsiblePayor : Article "US:7202" :=
  ⟨direct responsible (fun _ => stated 10000 60 true)⟩
def responsibleCA : Article "CA:19708" :=
  ⟨direct responsible (fun _ => (Printed.mk 2000 none false,"Penal Code 1170(h)."))⟩
def withheldCA : Article "CA:19709" :=
  ⟨direct Withholder.duty18662Or18666WithholdOrRemitAndFailure (fun _ => stated 1000 12)⟩
def wage (x : Bool × Bool × Bool) :=
  let (willful,falseRequiredStatement,omittedWouldIncrease) := x
  willful && (falseRequiredStatement || omittedWouldIncrease)
def employerStatement : Article "US:7205" :=
  ⟨direct (fun x : (Bool × Bool × Bool) × Bool => wage x.1 || x.2)
    (fun (_3402,_willfulFalseCertification3406) => stated 1000 12)⟩
def stateStatement : Article "CA:19711" := ⟨direct wage (fun _ => stated 1000 12)⟩
def mandate : Article "CA:19710" :=
  ⟨direct (fun x : Date × Date × Bool => x.2.2 && (days 60 x.1).stamp<x.2.1.stamp)
    (fun (_demand,_asOf,_noReturnInWindow) => "May petition for mandate. Costs to prevailing party.")⟩
def concession : Article "CA:19702" :=
  ⟨direct (fun requestApprovedByFTB : Bool => requestApprovedByFTB)
    (fun _ => "Prosecutor may compromise covered penalty.")⟩
def omittedReturn : Article "CA:19703" :=
  ⟨direct (fun certificateOfFailureByFTB : Bool => certificateOfFailureByFTB)
    (fun _ => "Prima facie evidence.")⟩
def limitationCA : Article "CA:19704" := ⟨onFacts (fun committed : Date => months committed 72)⟩
end TaxLaw.Proceedings
