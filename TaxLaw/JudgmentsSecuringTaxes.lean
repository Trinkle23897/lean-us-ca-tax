import TaxLaw.PropertyLevyPriority

namespace TaxLaw.StateProcedureLaw
open Lean CodeConstructionLaw
open California (Date)

structure DebtCertificate where
  part : String
  ftbCollectibleAsTax : Bool
  unpaid : ExciseSecurity.Amounts
  due : Date
  agency : Agency
  filedOrProposed : Date
  filed : Bool
  californiaCounty : Bool
  office : String
  nameOfLiablePerson : Bool
  recordAddress : Bool
  lastKnownAddress : Bool
  statesRequiredAmounts : Bool
  statesAgencyCompliance : Bool
  requestsJudgmentForAmount : Bool
  deriving Repr,ToJson,FromJson
def certificateSection (src : String) :=
  match src with
  | "19202" => "19201" | "38522" => "38521" | "6737" => "6736" | other => other
def receivingOffice (src : String) :=
  match certificateSection src with
  | "19201" => "court clerk" | "6736" => "superior court clerk" | "11495" => "county recorder" | _ => "county clerk"
def issueCertificate (src : String) (q : DebtCertificate) :=
  let s := certificateSection src
  let limit := if s == "38521" then 3 else if s == "6736" then 10 else if s == "11495" then 4 else 0
  let actor := if s == "19201" then Agency.franchiseBoard else .board
  let address := if s == "19201" || s == "32361" then q.lastKnownAddress else q.recordAddress
  q.agency == actor && q.californiaCounty && q.office == receivingOffice s && q.nameOfLiablePerson && address &&
   q.statesRequiredAmounts && q.statesAgencyCompliance && (s == "11495" || q.requestsJudgmentForAmount) &&
   (s != "19201" || ["10","11"].contains q.part || q.ftbCollectibleAsTax) &&
   q.due.valid && q.filedOrProposed.valid && q.due.stamp ≤ q.filedOrProposed.stamp &&
   ExciseSecurity.full q.unpaid > 0 && (limit == 0 || timeFrom (some q.due) limit q.filedOrProposed)
def recordBook (src part : String) :=
  match src with
  | "19202" => if part == "10" then "Personal Income Tax Judgments" else if part == "11" then
       "Bank and Corporation Tax Judgments" else "Personal Income Tax Judgments or Bank and Corporation Tax Judgments as appropriate"
  | "38522" => "Special Judgments for State Timber Yield Tax"
  | "32361" => "Special Judgment for State Excise Tax"
  | _ => "Special Judgments for State Retail Sales or Use Tax"
def certificateClauses (src : String) (q : DebtCertificate) :=
  let eligible := issueCertificate src q
  let mayFile := eligible && src == certificateSection src
  let enter := eligible && q.filed && (src != certificateSection src || src == "32361")
  [clause mayFile False (Effect.instruction ("May file the certificate with the " ++ receivingOffice src ++ " in any California county.")),
   clause (mayFile || enter) False (.cents (ExciseSecurity.full q.unpaid)),
   clause enter False (.instruction ("Clerk immediately enters judgment for the people against the debtor as certified. Optional loose-leaf book: " ++ recordBook src q.part ++ "."))]
def taxJudgmentRows (src : String) (q : DebtCertificate) : Plan Effect := ⟨src,[certificateClauses src q]⟩
def certificateExample : DebtCertificate :=
  ⟨"11",false,⟨710,30,20⟩,⟨2021,10,3⟩,.board,⟨2025,10,3⟩,true,true,"county recorder",
   true,true,true,true,true,true⟩
theorem certificate_clock_and_office :
    issueCertificate "11495" certificateExample ∧
    issueCertificate "11495" {certificateExample with filedOrProposed := ⟨2025,10,4⟩} = false ∧
    issueCertificate "38521" {certificateExample with office := "county clerk"} = false ∧
    issueCertificate "6736" {certificateExample with office := "superior court clerk"} := by decide +kernel

inductive JudgmentDocument where
  | abstract | copy | certificate | other
  deriving Repr,DecidableEq,ToJson,FromJson
structure Recording where
  form : JudgmentDocument
  inCounty : String
  day : Date
  deriving Repr,ToJson,FromJson
structure CountyJudgment where
  certificate : DebtCertificate
  judgmentUnder : String
  judgmentEntered : Option Date
  amountInJudgmentCents : Nat
  first : Recording
  -- Successive recordings with a county recorder in chronological order.
  extensions : List Recording
  targetCounty : String
  realPropertyAcquiredByDebtor : Date
  onDay : Date
  releasedOrDischarged : Bool
  executionRequestedBy : Option Agency
  deriving Repr,ToJson,FromJson
def operativeJudgment (src : String) :=
  if ["19203","19204","19205"].contains src then "19202"
  else if ["38523","38524"].contains src then "38522"
  else if src == "32362" then "32361" else "6737"
def filedDocument (src : String) (renewal : Bool) (doc : JudgmentDocument) :=
  if src == "11495" then doc == .certificate else
     doc == .abstract || (doc == .copy && !(src == "32362" && renewal))
structure CountySpan where
  clockStart : Date
  mostRecentFiling : Date
  lastTargetFiling : Option Date
  targetEnd : Option Date
  renewedInTarget : Bool
  deriving Repr,DecidableEq
def initialSpan (src : String) (q : CountyJudgment) : Option CountySpan := do
  let first := q.first
  let railroad := src == "11495"
  let d ← if railroad then some q.certificate.filedOrProposed else q.judgmentEntered
  guard (if railroad then issueCertificate src q.certificate && q.certificate.filed && d == first.day
         else q.judgmentUnder == operativeJudgment src && d.valid && d.stamp ≤ first.day.stamp)
  guard (first.day.valid && first.day.stamp ≤ q.onDay.stamp && filedDocument src false first.form)
  let fromDay := if src == "6738" || src == "38523" then d else first.day
  guard (Procedure.withinMonths fromDay 120 first.day)
  let record := if q.targetCounty == first.inCounty then some first.day else none
  return ⟨fromDay,first.day,record,record.map (fun _ => Procedure.months fromDay 120),false⟩
def extendRecording (src county : String) (s : CountySpan) (e : Recording) : Option CountySpan := do
  guard (e.day.valid && s.mostRecentFiling.stamp ≤ e.day.stamp)
  if !filedDocument src true e.form || !Procedure.withinMonths s.clockStart 120 e.day then return s
  if e.inCounty == county then return ⟨e.day,e.day,some e.day,some (Procedure.months e.day 120),true⟩
  return {s with clockStart := e.day, mostRecentFiling := e.day}
def countyTerm (src : String) (q : CountyJudgment) : Option CountySpan := do
  guard q.onDay.valid
  let start ← initialSpan src q
  let prior := q.extensions.filter fun e => e.day.stamp ≤ q.onDay.stamp
  prior.foldlM (extendRecording src q.targetCounty) start
-- The 2026 CDTFA Law Guide expressly includes after-acquired property in
-- §6738. The clause in the Leginfo §6738 snapshot is worded differently.
def disputedAcquisition (src : String) (q : CountyJudgment) (s : CountySpan) :=
  src == "6738" && s.lastTargetFiling.any (fun d => d.stamp < q.realPropertyAcquiredByDebtor.stamp)
def effectiveInCounty (q : CountyJudgment) (s : CountySpan) :=
  let acquired := q.realPropertyAcquiredByDebtor
  !q.releasedOrDischarged && acquired.valid && acquired.stamp ≤ q.onDay.stamp &&
    s.targetEnd.any (fun d => q.onDay.stamp < d.stamp)
def currentJudgmentLien (src : String) (q : CountyJudgment) :=
  (countyTerm src q).any (fun span => effectiveInCounty q span && !disputedAcquisition src q span)
def realPropertyRows (src : String) (q : CountyJudgment) : Plan Effect :=
  let rail := src == "11495"
  let value := if rail then ExciseSecurity.full q.certificate.unpaid else q.amountInJudgmentCents
  let span := countyTerm src q
  let limit := span.bind CountySpan.targetEnd
  let claimant := if ["19203","19204","19205"].contains src then Agency.franchiseBoard else .board
  let judgment := q.judgmentUnder == operativeJudgment src && q.onDay.valid &&
     q.judgmentEntered.any (fun d => d.valid && d.stamp ≤ q.onDay.stamp)
  let simple := ["19205","38524","6739"].contains src
  let execution := (simple || src == "32362") && judgment && q.executionRequestedBy == some claimant
  let coversProperty := !simple && (src != "19204" || span.any CountySpan.renewedInTarget)
  let lien := coversProperty && currentJudgmentLien src q
  let filing := if rail then certificateClauses src q.certificate else []
  ⟨src,[filing ++ [
    clause (!rail && !simple && src != "19204" && judgment) False
       (.instruction "An abstract or copy of the judgment may be recorded in any county."),
    clause (coversProperty && limit.isSome) False (.deadline (limit.getD q.onDay)),
    clause lien False (.instruction "Lien on the debtor's real property in the recording county with the force, effect and priority of a judgment lien."),
    clause lien False (.cents value),
    clause (coversProperty && limit == some q.onDay) False (.review "Verify the exact time of expiry or effective extension."),
    clause (src == "32362" && judgment) False (.instruction "Board acts for the people in all proceedings under this section."),
    clause execution False (.instruction "Execution shall issue as on other judgments. Hold sales as prescribed by the CCP."),
    clause (coversProperty && span.any (fun s => effectiveInCounty q s && disputedAcquisition src q s)) False
       (.review "Compare RTC §6738 with the CDTFA Law Guide concerning after-acquired property before enforcing.")]]⟩
def recordedCounty : CountyJudgment :=
  ⟨certificateExample,"38522",some ⟨2014,1,4⟩,760,⟨.copy,"A",⟨2016,3,5⟩⟩,
    [⟨.copy,"A",⟨2025,1,4⟩⟩],"A",⟨2020,5,9⟩,⟨2027,1,1⟩,false,some .board⟩
theorem judgment_and_record_clocks :
    currentJudgmentLien "38523" recordedCounty = false ∧
    currentJudgmentLien "19204" {recordedCounty with judgmentUnder := "19202"} ∧
    currentJudgmentLien "32362" {recordedCounty with judgmentUnder := "32361"} = false ∧
    currentJudgmentLien "38523" {recordedCounty with onDay := ⟨2022,1,2⟩} ∧
    currentJudgmentLien "6738" {recordedCounty with onDay := ⟨2022,1,2⟩, judgmentUnder := "6737"} = false :=
  by decide +kernel
end TaxLaw.StateProcedureLaw
