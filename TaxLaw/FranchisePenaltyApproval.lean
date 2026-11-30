import TaxLaw.SanctionNotice
import TaxLaw.FranchiseRightsAdministration
namespace TaxLaw.StateProcedureLaw
open Lean CodeConstructionLaw
open California (Date)
inductive ApprovalOfficial where
  | immediateSupervisor | higherDesignatedByExecutiveOrDelegate | other
  deriving Repr, ToJson, FromJson, DecidableEq
structure FTBApproval where
  action : Sanctions.Action
  official : ApprovalOfficial
  sectionNumber : Nat
  additionToTax : Bool
  subdivision19164b : Bool
  imposedOn : Date
  noticeIssued : Date
  deriving Repr, ToJson, FromJson
def currentApprovalAction (p : FTBApproval) : Sanctions.Action :=
  let skipDelay := p.additionToTax && [19131,19132,19136,19142].contains p.sectionNumber
  let skip19164 := p.additionToTax && p.imposedOn.year ≥ 2024 && p.sectionNumber == 19164 && p.subdivision19164b
  {p.action with
    timelyPersonalWrittenApprovalOfInitialFinding :=
      p.action.timelyPersonalWrittenApprovalOfInitialFinding && p.official != .other
    kind := if skipDelay then .delayOrEstimates else if skip19164 then .special6662b10 else .ordinary}
def penaltyApprovalRows (src : String) (p : FTBApproval) : Plan Effect :=
  let q := currentApprovalAction p
  let inScope := q.coveredIncludingAdditionOrAdditionalAmount
  let notice := inScope && p.noticeIssued.valid && p.noticeIssued.stamp > 20011231
  let penalty := inScope && p.imposedOn.valid && p.imposedOn.stamp > 20011231
  let a := Sanctions.noticeOf false q
  let row := directRow
  ⟨src,[
    row notice "Include name, section and description of computation. Provide computation on request." ++
      row (notice && !a.noticeSufficientHere) "Penalty notice incomplete." ++
      row (notice && a.computationStillOwedOnRequest) "Supply requested calculation.",
    row (penalty && a.needsWrittenApproval) "Personal written approval of the initial determination required." ++
      row (penalty && !a.notBarredUnderApprovalRule) "Imposition barred for lack of authorized approval.",
    row (penalty && !a.needsWrittenApproval) "Exempt from initial approval.",
    row (penalty && q.kind == .delayOrEstimates) "Specified addition for filing, payment or estimated tax.",
    row (penalty && q.kind == .special6662b10) "Section 19164(b) addition.",
    row (penalty && q.electronicallyAutomaticallyCalculated) "Automatically calculated electronically.",
    row (penalty && q.fromFederalAdjustmentRequiredUnder18622a) "Consequence of a reportable authority change or correction.",
    row inScope "Includes additions and additional amounts.",
    row (notice || penalty) "Notice or penalty after December 31, 2001.",
    row (penalty && p.additionToTax && p.imposedOn.year ≥ 2024) "Apply the amendment to additions imposed beginning January 1, 2024."]⟩
def stateApprovalCase : FTBApproval :=
  ⟨Sanctions.manual false false,.immediateSupervisor,19164,true,true,⟨2024,1,1⟩,⟨2024,1,4⟩⟩
theorem approval_and_computation_are_separate :
    let q := stateApprovalCase
    (Sanctions.noticeOf false (currentApprovalAction q)).notBarredUnderApprovalRule ∧
    (Sanctions.noticeOf false (currentApprovalAction q)).computationStillOwedOnRequest ∧
    !(Sanctions.noticeOf false (currentApprovalAction {q with subdivision19164b := false})).notBarredUnderApprovalRule :=
    by decide +kernel
end TaxLaw.StateProcedureLaw
