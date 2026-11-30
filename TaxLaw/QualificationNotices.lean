import TaxLaw.ReceiverAndDebtor
namespace TaxLaw.StateProcedureLaw
open Lean CodeConstructionLaw
open California (Date)

inductive InsolvencyOfficer where
  | title11Trustee | receiver | creditorsAssignee | likeFiduciary | other
  deriving Repr, DecidableEq, ToJson, FromJson
structure OfficerNotice where
  file : InsolvencyFile
  role : InsolvencyOfficer
  qualifiedOn : Date
  requiredByRegulation : Bool
  exemptedByRegulation : Bool
  regulatoryDue : Option Date
  deliveredAsPrescribed : Bool
  ftbReceivedOn : Option Date
  ordinaryMailing : AssessmentFacts
  -- Other NPA periods can be evaluated individually. These are the
  -- unadjusted anchor and endpoint before any §19089 suspension.
  separatePeriod : Option (Date × Date)
  deriving Repr, ToJson, FromJson
def obligatedOfficer (x : OfficerNotice) :=
  x.qualifiedOn.valid && x.qualifiedOn.stamp ≤ x.file.today.stamp && x.role != .other &&
    (x.role != .title11Trustee || inBankruptcy x.file) && x.requiredByRegulation && !x.exemptedByRegulation
def suspendingOfficer (x : OfficerNotice) :=
  obligatedOfficer x && (inBankruptcy x.file || (x.role == .receiver && inReceivership x.file))
def usableOfficerNotice (x : OfficerNotice) :=
  validInsolvencyFile x.file && x.qualifiedOn.valid && x.file.instituted.stamp ≤ x.qualifiedOn.stamp &&
    x.regulatoryDue.all Date.valid && x.ftbReceivedOn.all (fun d => d.valid && x.qualifiedOn.stamp ≤ d.stamp)
def officerReceipt (x : OfficerNotice) :=
  x.ftbReceivedOn.filter (fun d => d.stamp ≤ x.file.today.stamp && x.deliveredAsPrescribed)
def qualificationStop (x : OfficerNotice) : Option StopInterval :=
  let first := x.file.instituted
  let known := officerReceipt x
  let cap := civilDay (Procedure.months first 24)
  let unboundedThrough := civilDay (known.getD x.file.today) + 31
  if usableOfficerNotice x && suspendingOfficer x then
    some ⟨civilDay first,min cap unboundedThrough,known.isNone && unboundedThrough < cap⟩ else none
theorem qualification_capped_at_two_years (x : OfficerNotice) (st : StopInterval)
    (h : qualificationStop x = some st) :
    st.afterLast ≤ civilDay (Procedure.months x.file.instituted 24) := by
  unfold qualificationStop at h
  dsimp only at h
  split at h
  · cases h
    exact Nat.min_le_left ..
  · cases h
def stoppedMailingPeriod (x : OfficerNotice) (st : StopInterval) : Option Remedy.Expiry := do
  if let some (a,b) := x.separatePeriod then
    guard (a.valid && b.valid && a.stamp ≤ b.stamp)
    return stayedLimit a b [st]
  let q := x.ordinaryMailing
  guard (q.asOf == x.file.today && clockFactsUsable q)
  if absenceOrFraud q then return .noGeneralLimit
  guard (!q.falseOrFraudulent)
  let d ← assessmentAnchor q
  return stayedLimit d (Procedure.months d 48) (st::effectiveMailStops q)
def officerNoticeRows (src : String) (x : OfficerNotice) : Plan Effect :=
  let q := x.file
  let officer := x.role != .other && (x.role != .title11Trustee || inBankruptcy q)
  let give := usableOfficerNotice x && obligatedOfficer x
  let st := qualificationStop x
  let term := st.bind (stoppedMailingPeriod x)
  let length := st.map (fun p => p.afterLast-p.first)
  let received := officerReceipt x
  let overdue := x.regulatoryDue.any (fun d => d.stamp < (received.getD q.today).stamp)
  ⟨src,[
    [clause officer False (.instruction "FTB may prescribe exemptions and the time and manner of giving notice of qualification."),
     clause give False (.instruction "Notify FTB of qualification as prescribed."),
     clause (give && x.regulatoryDue.isSome) False (.deadline (x.regulatoryDue.getD q.today)),
     clause (give && overdue) False (.instruction "The regulatory notice period has elapsed without timely receipt in the prescribed manner."),
     clause (officer && !usableOfficerNotice x) False (.review "Check the proceeding, qualification, regulations and notice dates.")],
    [clause st.isSome False (.instruction "Suspend mailing limitations from institution through thirty days after FTB receives notice, up to two years."),
     clause (st.any (fun p => !p.unresolved)) False (.days (length.getD 0)),
     clause st.isSome False (limitEffect term),
     clause (st.isSome && x.separatePeriod.isNone) False
        (.instruction "The date is the suspended §19057(a) period before admissions, waivers, competing periods and holiday rollover.")]]⟩
def officerNoticeExample : OfficerNotice :=
  ⟨insolventTaxpayer,.receiver,⟨2025,7,3⟩,true,false,some ⟨2025,8,2⟩,true,
    some ⟨2025,7,10⟩,{pausedNoticeExample with asOf := insolventTaxpayer.today},none⟩
theorem qualification_and_other_stops_overlap :
    let x := officerNoticeExample
    (qualificationStop x).bind (stoppedMailingPeriod x) = some (.finite ⟨2026,6,24⟩) ∧
    (qualificationStop {x with ftbReceivedOn := none}).any (·.unresolved) ∧
    (qualificationStop {x with exemptedByRegulation := true}).isNone ∧
    (qualificationStop {x with role := .creditorsAssignee}).isNone := by decide +kernel

structure EmergencyRegulation where
  prescribedByFTB : Bool
  article5Provision : Nat
  necessaryToAdminister : Bool
  deriving Repr, ToJson, FromJson
def emergencyRegulationRows (src : String) (q : EmergencyRegulation) : Plan Effect :=
  let covered := q.prescribedByFTB && 19081 ≤ q.article5Provision &&
    q.article5Provision ≤ 19093 && q.necessaryToAdminister
  ⟨src,[directRow covered "FTB may prescribe rules and regulations necessary to carry out this article."]⟩
end TaxLaw.StateProcedureLaw
