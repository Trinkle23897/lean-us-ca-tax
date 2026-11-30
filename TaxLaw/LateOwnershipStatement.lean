import TaxLaw.TitleReport
import TaxLaw.TaxProcedureDecisions
namespace TaxLaw.RealEstateLaw
open Lean
open TaxLaw.ReturnsAndCollectionLaw (resolve permits Resolution casesFor resolve_by_cases prescribed_effect)
open California (Date)
open California.Statute (plusDays)
open Title (Demand Relief)
deriving instance Repr, ToJson for Demand, Relief

-- Dates of completed filings include any valid postmark treatment.
-- Amounts already refer to the affected portion under §482(d)(1).
structure MissingStatement where
  entityReport480_1or2 : Bool
  event : Option Date
  properWrittenRequest : Option Date
  evaluatedOn : Date
  completeValidFiling : Option Date
  missingInformationAfterSecondRequest : Bool
  alreadyAssessedPenaltyForTransfer : Bool
  applicableProratedTaxCents : Nat
  homeowner : Bool
  willful : Bool
  interveningBonaFidePurchaserOrLien : Bool
  noSpecialDateRule : Bool
  deriving Repr, ToJson, FromJson

def timeLimit (q : MissingStatement) : Option Date :=
  (if q.entityReport480_1or2 then Title.earlier q.event q.properWrittenRequest
   else q.properWrittenRequest).map (plusDays 90)

def failureAt (q : MissingStatement) : Title.Failure :=
  let late := (timeLimit q).any (fun d => d.stamp<q.evaluatedOn.stamp &&
                                     !q.completeValidFiling.any (fun f => f.stamp≤d.stamp))
  let missing := q.properWrittenRequest.isSome && q.missingInformationAfterSecondRequest
  ⟨q.entityReport480_1or2,late,missing,q.alreadyAssessedPenaltyForTransfer,
   q.applicableProratedTaxCents,q.homeowner,q.willful,q.interveningBonaFidePurchaserOrLien⟩

structure PetitionToAbate where
  notice : Date
  completeToRightOffice : Option Date
  writtenToBoard : Option Date
  noticeOfErrorToBoth : Option Date
  entityPenalty : Bool
  countyAutomaticResolution : Bool
  establishedCauseOrdinaryCareAbsenceOfWillfulNeglect : Bool
  assessorFoundBoardRequestInformationErroneous : Bool
  deriving Repr, ToJson, FromJson

def groundsForRelief (p : PetitionToAbate) : Title.Appeal :=
  let deadline := plusDays 60 p.notice
  let filed := fun (d : Option Date) => d.any (fun u => u.stamp≤deadline.stamp)
  ⟨p.entityPenalty,p.countyAutomaticResolution,p.completeToRightOffice.isSome,
    filed p.completeToRightOffice,filed p.writtenToBoard,p.establishedCauseOrdinaryCareAbsenceOfWillfulNeglect,
    p.assessorFoundBoardRequestInformationErroneous,filed p.noticeOfErrorToBoth⟩

inductive MissingReport where
 | penalty (x : MissingStatement)
 | successor (missed480b : Bool)
 | cancel (x : PetitionToAbate)
 deriving Repr, ToJson, FromJson

inductive Compliance where
 | noPenaltyHere
 | successorSubjectTo482
 | additional (lastDay : Option Date) (charge : Demand) (onlyUnsecuredAgainstDefaulter : Bool)
 | cancelOrRefundIfAbated (relief : Relief) (lastApplication : Date)
 deriving Repr, ToJson, DecidableEq

def filingConsequence : String → MissingReport → Option (Resolution Compliance)
 | "482.1", .successor b => some (.onlyWhen b .noPenaltyHere .successorSubjectTo482)
 | "482", .penalty p => do
    let events := p.event.toList ++ p.properWrittenRequest.toList ++ p.completeValidFiling.toList
    guard (p.noSpecialDateRule && p.evaluatedOn.valid &&
         events.all (fun d => d.valid && d.stamp ≤ p.evaluatedOn.stamp))
    guard (!p.missingInformationAfterSecondRequest || (p.properWrittenRequest.isSome &&
                                                        p.completeValidFiling.isNone))
    let cost := Title.addOnce (failureAt p)
    return ⟨cost  !=  .none,p.interveningBonaFidePurchaserOrLien,.noPenaltyHere,
       .additional (timeLimit p) cost false,.additional (timeLimit p) cost true⟩
 | "483", .cancel x => do
    let events := x.writtenToBoard.toList ++ x.noticeOfErrorToBoth.toList
    guard (x.notice.valid && x.completeToRightOffice.all Date.valid &&
           events.all (fun d => d.valid && x.notice.stamp≤d.stamp))
    let decision := Title.abate (groundsForRelief x)
    let last := plusDays 60 x.notice
    return ⟨decision  !=  .none,decision == .must,.cancelOrRefundIfAbated .none last,
          .cancelOrRefundIfAbated .may last,.cancelOrRefundIfAbated .must last⟩
 | _,_ => none

theorem county_clock_needs_request (q : MissingStatement) (localTax : q.entityReport480_1or2=false)
    (unsent : q.properWrittenRequest=none) : Title.addOnce (failureAt q) = .none := by
  simp [Title.addOnce,failureAt,timeLimit,localTax,unsent]

def missedByOne (corporate sent : Bool) : MissingReport :=
  let start : Date := ⟨2025,7,1⟩
  .penalty ⟨corporate,some start,if sent then some start else none,⟨2025,9,30⟩,
             none,false,false,6000000,true,false,true,true⟩

def notifyError (days : Nat) : MissingReport :=
  let start : Date := ⟨2025,8,1⟩
  .cancel ⟨start,none,none,some (plusDays days start),true,false,false,true⟩

set_option maxRecDepth 18000 in
theorem who_starts_clock :
   resolve (filingConsequence "482") (missedByOne false false) = some .noPenaltyHere ∧
   resolve (filingConsequence "482") (missedByOne false true) =
        some (.additional (some ⟨2025,9,29⟩) (.mustAdd 5000000) true) ∧
   resolve (filingConsequence "482") (missedByOne true false) =
        some (.additional (some ⟨2025,9,29⟩) (.mustAdd 6000000) true) := by decide +kernel

theorem charge_or_waive (k : String) (x : MissingReport) (v : Compliance) :
    resolve (filingConsequence k) x=some v ↔ permits (filingConsequence k) x v :=
  prescribed_effect (filingConsequence k) x v
end TaxLaw.RealEstateLaw
