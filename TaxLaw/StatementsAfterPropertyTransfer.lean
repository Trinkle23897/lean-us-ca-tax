import TaxLaw.LocalAppealWindows
import TaxLaw.CountyOwnershipStatements
import TaxLaw.EntityHeldRealty
import TaxLaw.LateOwnershipStatement
namespace TaxLaw.StateProcedureLaw
open Lean CodeConstructionLaw
open California (Date)

structure StatementFields where
  property : Bool
  parties : Bool
  date : Bool
  considerationAndTerms : Bool
  germaneAndBoeFields : Bool
  prescribedNotice : Bool
  boldTitleSize : Nat
  boldBodySize : Nat
  deriving Repr, ToJson, FromJson
def transferItems (x : StatementFields) := x.property && x.parties && x.date && x.germaneAndBoeFields
def printedNotice (x : StatementFields) := x.prescribedNotice && x.boldTitleSize≥12 && x.boldBodySize≥8
structure DirectChange where
  ordinary : Title.OrdinaryFiling
  fieldsIncludingAttachedDeed : StatementFields
  perjury : Bool
  relief69_5Notice : Bool
  event : Date
  inventoryOrRecording : Option Date
  placedWithRecorder : Bool
  delivered : Option Date
  prepaidAddressed : Bool
  governmentInterestRenewal : Bool
  preliminary : Title.Preliminary
  deriving Repr, ToJson, FromJson
def assessorFileDate (p : DirectChange) :=
  let mark := p.ordinary.properUSPostmarkOrCourierCertification
  if !p.placedWithRecorder && p.prepaidAddressed && mark.isSome then mark else p.delivered
def assistanceRule := regionalRow true "No liability or suit from assisting transferee in preparation."
def noAssistanceDuty := regionalRow true "No duty to furnish preparation assistance."
def directChangeRows (src : String) (p : DirectChange) : Plan RegionalEffect :=
  let t := p.ordinary
  let fields := p.fieldsIncludingAttachedDeed
  let time := Title.whenOrdinary t
  let ordinary := time != .none && !p.governmentInterestRenewal
  let death := t.interestInRealtyPassesAtDeath
  let sameDay := time == .atRecording
  let due := RealEstateLaw.statementDay time p.event p.inventoryOrRecording
  let filed := assessorFileDate p
  let onTime := due.any (fun d => filed.any (fun f =>
    f.valid && p.event.stamp≤f.stamp && f.stamp≤d.stamp && (!sameDay || f.stamp==d.stamp)))
  let signer := Title.validSigner t.entity t.signer
  let valid := transferItems fields && fields.considerationAndTerms
  let attached := t.attachedToDeed && p.placedWithRecorder
  let notice := !attached && ordinary
  let q := p.preliminary
  let (fee,exempt,signed,proceed) := Title.preliminary q
  let pre := q.day.stamp≥19850701 && !exempt && !p.governmentInterestRenewal
  match src with
  | "480" => ⟨src,[regionalRow (ordinary && !death) "Local transferee files signed statement in situs county.",
      regionalRow (ordinary && death) (if t.probate then "Personal representative files in each county by inventory and appraisal."
        else if t.byTrust then "Trustee files in each county." else "Transferee files in each county.") ++ deadlineOptionRow (ordinary && death) due,
      regionalRow ordinary Title.contents ++ parcelTest (ordinary && valid && (attached || (p.perjury && p.relief69_5Notice))),
      regionalRow notice "Important Notice.", parcelTest (notice && printedNotice fields),
      regionalRow notice "Use prescribed deadline, section 482 penalty and collection warning.",
      regionalRow attached "May omit declaration, notice and duplicate deed information.",
      deadlineOptionRow (ordinary && !death) due ++
        parcelTest (ordinary && onTime && signer && valid && (attached || p.perjury) && (death || p.placedWithRecorder == sameDay)) ++
        regionalRow true "Do not refuse or delay recording because of missing or incomplete statement.",
      regionalRow (ordinary && p.placedWithRecorder) "Promptly transmit original or true copy with 255.7 documents.",
      regionalRow (ordinary && !p.placedWithRecorder) "Properly addressed prepaid mail permitted.",
      startsOn (ordinary && filed.isSome) (filed.getD p.event), parcelTest signer, assistanceRule,noAssistanceDuty]⟩
  | "480.3" => ⟨src,[regionalRow pre "Assessor and recorder supply free PCOR on request. Transferee completes and may file concurrently." ++
      parcelTest (pre && signed), regionalRow (pre && fee>0) "Optional additional recording fee." ++ regionalAmount pre (100*fee),
      regionalRow (pre && proceed) "Tender of extra fee protects recording.",regionalRow pre "Additional information authority.",
      regionalRow q.taxDefaultPurchaser3716or3811 "Deemed compliance.",
      regionalRow (q.simultaneousIntermediateConsecutiveRecording || q.prescribedTrusteeForeclosureDeed) "Exempt from PCOR and fee.",
      parcelTest pre]⟩
  | _ => ⟨src,[regionalRow true Title.contents ++ parcelTest valid,
      regionalRow true "BOE prescribes uniform form after consultation with California Assessors' Association and interested parties."]⟩
def titleFields : StatementFields := ⟨true,true,true,true,true,true,12,8⟩
def deedNotice : DirectChange :=
  ⟨⟨true,false,false,false,false,false,.transferee,none,some ⟨2025,9,29⟩⟩,
    titleFields,true,true,⟨2025,7,1⟩,some ⟨2025,7,15⟩,false,some ⟨2025,10,1⟩,true,false,
    ⟨⟨2025,7,1⟩,false,false,false,true,true,.agentOrEmployeeInWriting,true,true⟩⟩
theorem reporting_agent_not_pcor :
    Title.validSigner (some .corporation) .agentOrEmployeeInWriting = true ∧
    (Title.preliminary deedNotice.preliminary).2.2.1 = false := by decide

structure EntityChange where
  transaction : Option Title.EntityCase
  writtenRequestToThisParty : Title.Filing
  fields : StatementFields
  listsAllCounties : Bool
  originalCoowners : Bool
  recordsRequested : Bool
  deriving Repr, ToJson, FromJson
def statementForParty (control : Bool) (x : EntityChange) : Option Title.Filing := do
  let report := if control then Title.Report.acquirer480_1 else .entity480_2
  if let some event := x.transaction then
    let bill ← (Title.evaluate event).toOption
    if bill.reportingPartyForChange == report then
      let filing := Title.requiredFiling event
      return {filing with writtenBOERequest := Title.earlier filing.writtenBOERequest x.writtenRequestToThisParty.writtenBOERequest}
  return {x.writtenRequestToThisParty with change := none}
def entityChangeRows (src : String) (p : EntityChange) : Plan RegionalEffect :=
  let control := src == "480.1"
  let f := statementForParty control p
  let clock := f.bind Title.clock
  let need := clock.isSome
  let complete := transferItems p.fields && p.listsAllCounties && (control || p.originalCoowners)
  ⟨src,[seek f.isNone "Check section 64 transfer facts and address each BOE request separately." ++
      regionalRow need (if control then "Acquirer files in Sacramento." else "Entity files in Sacramento.") ++
      deadlineOptionRow need (clock.map (California.Statute.plusDays 90)) ++ parcelTest (complete && f.any Title.within90),
    parcelTest (need && complete && f.any (·.perjuryAndComplete)) ++ regionalRow need "Use BOE items prescribed after assessor association consultation.",
    parcelTest (need && printedNotice p.fields),regionalRow need "Include Important Notice of event and request duties and earlier 90-day penalty clock.",
    parcelTest (need && f.any (fun s => Title.validSigner s.filerType s.signer)),assistanceRule,noAssistanceDuty,
    regionalRow true "BOE or assessor may inspect records." ++ regionalRow p.recordsRequested "Make records available during normal business hours.",
    regionalRow true "Board denotes State Board of Equalization."]⟩
def transferredShares (control : Bool) : EntityChange :=
  let e := Title.sampleControl true control false false
  ⟨some e,Title.requiredFiling e,titleFields,true,true,true⟩
end TaxLaw.StateProcedureLaw
