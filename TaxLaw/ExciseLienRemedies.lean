import TaxLaw.CreationOfStateLiens

namespace TaxLaw.StateProcedureLaw
open CodeConstructionLaw Lean
open California (Date)

structure LienSubordination where
  -- The article creating this lien, or the entire part for §11496.
  coveredLien : Bool
  amounts : ExciseSecurity.Amounts
  alternativeLien : Bool
  otherProperty : Bool
  boardFindsSecuritySufficient : Bool
  boardFindsPrincipalAndPenaltySafe : Bool
  boardFindsInterestSafe : Bool
  boardFindsRepresentedLiabilityUnenforceable : Bool
  boardFindsAccruedInterestUnenforceable : Bool
  boardCertificateOfRelease : Bool
  boardCertificateOfSubordination : Bool
  deriving Repr,ToJson,FromJson
def otherSecurity (src : String) (q : LienSubordination) :=
  q.boardFindsSecuritySufficient &&
    (if src == "38525" then q.alternativeLien || q.otherProperty
     else q.alternativeLien && q.otherProperty)
def canSubordinate (src : String) (q : LienSubordination) :=
  q.coveredLien && (otherSecurity src q || (q.boardFindsPrincipalAndPenaltySafe &&
     (src == "50124" || q.amounts.interest == 0 || q.boardFindsInterestSafe)))
def unenforceableLien (src : String) (q : LienSubordination) :=
  q.coveredLien && q.boardFindsRepresentedLiabilityUnenforceable &&
    (src == "50124" || q.amounts.interest == 0 || q.boardFindsAccruedInterestUnenforceable)
def lienSubordinationRows (src : String) (q : LienSubordination) : Plan Effect :=
  ⟨src,[
     directRow (canSubordinate src q) "Board may release all or any of the property at any time, or subordinate to other liens and encumbrances.",
     directRow (unenforceableLien src q) "Board may release the legally unenforceable lien.",
     [clause q.boardCertificateOfRelease False (.instruction "Conclusive evidence of release as certified."),
      clause q.boardCertificateOfSubordination False (.instruction "Conclusive evidence of subordination as certified.")]]⟩
def subordinateExample : LienSubordination :=
  ⟨true,⟨4800,200,300⟩,false,false,false,true,false,true,false,false,false⟩
theorem interest_exception_for_storage :
    canSubordinate "50124" subordinateExample ∧ canSubordinate "32364" subordinateExample = false ∧
    unenforceableLien "50124" subordinateExample ∧ unenforceableLien "45452" subordinateExample = false :=
  by decide +kernel

structure RecordingWarning where
  under7150Or7220 : Bool
  issuedJeopardyUnder : Option String
  filedOrToFile : Date
  authorityAndRemediesStated : Bool
  statedEarliest : Option Date
  mailedToPayer : Option Date
  countiesForSameLiability : Nat
  mailingsForSameLiability : Nat
  deriving Repr,ToJson,FromJson
def preliminaryRequired (jeopardy : Option String) (p : RecordingWarning) :=
  p.under7150Or7220 && !(jeopardy.isSome && p.issuedJeopardyUnder == jeopardy)
def earliestRecord (p : RecordingWarning) : Option Date := do
  let mailed ← p.mailedToPayer
  let earliest ← p.statedEarliest
  guard (p.authorityAndRemediesStated && mailed.valid && earliest.valid &&
    (California.Statute.plusDays 30 mailed).stamp ≤ earliest.stamp)
  return earliest
def recordingTimely (p : RecordingWarning) :=
  p.filedOrToFile.valid && (earliestRecord p).any (fun d => d.stamp ≤ p.filedOrToFile.stamp)

structure MistakenFiling where
  warning : RecordingWarning
  filed : Bool
  recorded : Bool
  agencyFoundError : Bool
  determinedOn : Option Date
  receivedRecordingInfo : Option Date
  obstructsLawfulTransaction : Bool
  erroneousLienReleased : Bool
  reportingCompanyCopiesRequested : Bool
  agencyFindsCollectionFacilitated : Bool
  agencyFindsBestForState : Bool
  agencyFindsBestForPayer : Bool
  agencyFindsBestForOther : Bool
  otherIsDistinctCoOwner : Bool
  deriving Repr,ToJson,FromJson
def correctRecord (src : String) (q : MistakenFiling) :=
  q.agencyFoundError && (q.recorded || (q.filed && src != "46626"))
def releaseWithinWeek (src : String) (q : MistakenFiling) : Option Date := do
  guard (correctRecord src q)
  let error ← q.determinedOn
  let info ← q.receivedRecordingInfo
  guard (error.valid && info.valid)
  return California.Statute.plusDays 7 (Procedure.later error (some info))
def sharedProperty (q : MistakenFiling) :=
  q.otherIsDistinctCoOwner && q.agencyFindsBestForOther && q.agencyFindsBestForState
def equitableRelease (src : String) (q : MistakenFiling) :=
  (q.filed || q.recorded) && (q.agencyFindsCollectionFacilitated ||
    (q.agencyFindsBestForState && q.agencyFindsBestForPayer) || (src != "32475" && sharedProperty q))
def correctiveRows (src : String) (jeopardy : Option String) (q : MistakenFiling) : Plan Effect :=
  let p := q.warning
  let officer := if src == "32475" then "Board" else "Department"
  let required := preliminaryRequired jeopardy p
  let onlyOne := p.countiesForSameLiability > 1
  let earliest := earliestRecord p
  let mistake := correctRecord src q
  let byDay := releaseWithinWeek src q
  let first := [
    clause required False (Effect.instruction (officer ++
      " must mail the statutory authority, earliest filing or recording date and preventive remedies at least 30 days in advance.")),
    clause (required && earliest.isSome) False (.deadline (earliest.getD p.filedOrToFile)),
    clause (required && !recordingTimely p) False (.review "Check notice contents, mailing and the waiting period."),
    clause (required && onlyOne) False (.instruction "One preliminary notice for this liability across counties."),
    clause (required && onlyOne && p.mailingsForSameLiability != 1) False (.review "Check number of notices sent.")]
  let exceptionRows := if jeopardy.isSome then
    [directRow (p.under7150Or7220 && !required) "Listed jeopardy determinations are exempt from preliminary notice."] else []
  let correction := [
    clause mistake False (Effect.instruction (officer ++
      " must mail a release stating filing in error to the payer and recording entity as soon as possible.")),
    clause byDay.isSome False (.deadline (byDay.getD p.filedOrToFile)),
    clause (mistake && byDay.isNone) False (.review "Find both dates. The seven-calendar-day outside limit follows the later event."),
    clause (mistake && q.obstructsLawfulTransaction) False
      (.instruction "Immediately issue a release to the payer and recording entity.")]
  let reporting := [
    clause q.erroneousLienReleased False (Effect.instruction "Mail notice of the erroneous lien's release to the payer."),
    clause (q.erroneousLienReleased && q.reportingCompanyCopiesRequested) False
      (.instruction "Mail a copy to major credit reporting companies in the filing or recording county.")]
  let ability := directRow (equitableRelease src q) (officer ++ " may release or subordinate the lien.")
  let grounds := if src == "32475" then [] else [
    directRow q.agencyFindsCollectionFacilitated "Facilitates collection.",
    directRow (q.agencyFindsBestForState && q.agencyFindsBestForPayer) "Best interests of the state and the payer.",
    directRow (sharedProperty q) "Best interests of the state and another party sharing an interest in this property.",
    directRow true "These amendments declare existing law."]
  ⟨src,[first] ++ exceptionRows ++ [correction,reporting,ability] ++ grounds⟩
def inaccurateNotice : MistakenFiling :=
  ⟨⟨true,some "32311",⟨2025,7,1⟩,true,some ⟨2025,7,1⟩,some ⟨2025,6,1⟩,2,1⟩,
    true,true,true,some ⟨2025,7,5⟩,some ⟨2025,7,7⟩,true,false,true,false,true,false,true,true⟩
theorem warning_and_joint_interest :
    preliminaryRequired (some "32311") inaccurateNotice.warning = false ∧
    preliminaryRequired none inaccurateNotice.warning ∧ recordingTimely inaccurateNotice.warning ∧
    releaseWithinWeek "46626" inaccurateNotice = some ⟨2025,7,14⟩ ∧
    equitableRelease "32475" inaccurateNotice = false ∧ equitableRelease "40215" inaccurateNotice :=
  by decide +kernel
end TaxLaw.StateProcedureLaw
