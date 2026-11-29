import TaxLaw.AccuracyOverrides
namespace TaxLaw.Sanctions
open SourceReading Procedure Merchants Lean
inductive Charge where
  | ordinary | delayOrEstimates | special6662b9 | special6662b10
  deriving Repr,ToJson,FromJson,DecidableEq
structure Action where
  coveredIncludingAdditionOrAdditionalAmount : Bool
  kind : Charge
  electronicallyAutomaticallyCalculated : Bool
  fromFederalAdjustmentRequiredUnder18622a : Bool
  timelyPersonalWrittenApprovalOfInitialFinding : Bool
  includesName : Bool
  includesSection : Bool
  describesComputation : Bool
  includesComputation : Bool
  separateComputationRequested : Bool
  providedOnRequest : Bool
  deriving Repr,ToJson,FromJson
def excluded (us : Bool) (x : Action) :=
  x.electronicallyAutomaticallyCalculated || x.kind == .delayOrEstimates ||
  x.kind == .special6662b10 || (us && x.kind == .special6662b9) ||
  (!us && x.fromFederalAdjustmentRequiredUnder18622a)
structure Notice where
  needsWrittenApproval : Bool
  notBarredUnderApprovalRule : Bool
  noticeSufficientHere : Bool
  computationStillOwedOnRequest : Bool
  deriving Repr,DecidableEq,ToJson
def info (us exempt : Bool) (x : Action) : Notice :=
  ⟨!exempt,exempt || x.timelyPersonalWrittenApprovalOfInitialFinding,
    x.includesName && x.includesSection && (if us then x.includesComputation else x.describesComputation),
    !us && x.separateComputationRequested && !x.providedOnRequest⟩
def noticeOf (us : Bool) (x : Action) := info us (excluded us x) x
def oversee (us : Bool) :=
  checked Action.coveredIncludingAdditionOrAdditionalAmount (excluded us)
     (info us false) (info us true) (noticeOf us)
     (fun x _ => by unfold noticeOf; cases excluded us x <;> rfl)
def supervisor : Article "US:6751" := ⟨oversee true⟩
def penaltyNotice : Article "CA:19187" := ⟨oversee false⟩
theorem approved_or_excepted (us : Bool) (x : Action) :
    (noticeOf us x).notBarredUnderApprovalRule = true ↔
      x.timelyPersonalWrittenApprovalOfInitialFinding = true ∨ excluded us x = true := by
  simp [noticeOf,info,or_comm]
theorem exception_no_notice_waiver (us : Bool) (x : Action) (no : x.includesSection = false) :
    (noticeOf us x).noticeSufficientHere = false := by simp [noticeOf,info,no]
structure Notices where
  us : Notice
  ftb : Notice
  deriving Repr,DecidableEq,ToJson
def approvalPair (x : Action) : Except String Notices := do
  if !x.coveredIncludingAdditionOrAdditionalAmount || x.kind == .special6662b9 then
    throw "Use the covered 2025 analogues only, with actual supervisory capacity and timing verified."
  return ⟨noticeOf true x,noticeOf false x⟩
def manual (fromFed electronic : Bool) : Action :=
  ⟨true,.ordinary,electronic,fromFed,false,true,true,true,false,true,false⟩
end TaxLaw.Sanctions
