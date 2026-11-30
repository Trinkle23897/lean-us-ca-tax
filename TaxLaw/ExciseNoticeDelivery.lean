import TaxLaw.PublicTaxWarrants
import TaxLaw.DeterminationService
namespace TaxLaw.StateProcedureLaw
open CodeConstructionLaw Lean
open California (Date)

inductive RecipientPosition where
  | taxpayer | feePayer | electricUtility | electricityConsumer | serviceSupplier
  | seller | serviceUser | motorFuelSupplier | fuelUser | retailer | tangiblePropertyUser
  | claimant | other
  deriving Repr, DecidableEq, ToJson, FromJson
inductive ServiceRoute where
  | post (sealed prepaid recordAddress uspsFacility regularlyProvided : Bool)
  | hand (toNamedRecipient corporation ccpSummonsDesignee : Bool)
  | electronic (securePortal requested noMailEvidence priorEmail : Bool)
  | other
  deriving Repr, ToJson, FromJson
structure AssessmentDelivery where
  issuer : Agency
  position : RecipientPosition
  namesCorrectParty : Bool
  written : Bool
  route : ServiceRoute
  day : Date
  deriving Repr, ToJson, FromJson
def assessmentRecipient (sec : String) (p : RecipientPosition) : Bool :=
  match sec with
  | "6486" => p == .retailer || p == .tangiblePropertyUser
  | "40076" => p == .electricUtility || p == .electricityConsumer
  | "41075" => p == .serviceSupplier || p == .seller || p == .serviceUser
  | "46202" | "43201.01" | "45201" | "50113" | "55061" => p == .feePayer
  | "32271" | "43201" => p == .taxpayer
  | "7671" => p == .motorFuelSupplier
  | "8781" => p == .fuelUser
  | _ => true
def assessmentIssuer (sec : String) : Agency := if sec == "32271" then .board else .department
def recognizedDispatch (sec : String) (q : AssessmentDelivery) : Merchants.Service :=
  match q.route with
  | .post sealed prepaid address provided regular =>
      let postal := provided && (regular || ["60311","7671","8781"].contains sec)
      if sealed && prepaid && address && postal then .uspsSealedPrepaidRecordAddress q.day else .other
  | .hand direct corporation designee =>
      if direct || (corporation && designee) then .personallyProperIncludingCorporateDesignee q.day else .other
  | .electronic secure asked noMail email =>
      if secure then .securePortal asked noMail email q.day else .other
  | .other => .other
def serviceDayBy (sec : String) (q : AssessmentDelivery) : Option Date :=
  ReturnsAndCollectionLaw.officialDay ⟨.deficiency,q.written && q.namesCorrectParty,recognizedDispatch sec q,false⟩
def assessmentServiceDay (sec : String) (q : AssessmentDelivery) : Option Date := do
  guard (q.issuer == assessmentIssuer sec && assessmentRecipient sec q.position)
  serviceDayBy sec q
def determinationNotices (sec : String) (made : Bool) (q : AssessmentDelivery) :=
  let service := assessmentServiceDay sec q
  let complete := made && service.isSome
  let route := recognizedDispatch sec q
  let postal := match route with | .uspsSealedPrepaidRecordAddress _ => true | _ => false
  let hand := match route with | .personallyProperIncludingCorporateDesignee _ => true | _ => false
  let reasons := match route with
     | .securePortal requested noMail email _ => (requested,noMail && email)
     | _ => (false,false)
  let portal := reasons.1 || reasons.2
  let validOn (yes : Bool) (event : String) := [
    clause (complete && yes) False (Effect.instruction event),
    clause (complete && yes) False (.deadline q.day)]
  [[clause made False (.instruction (agencyName (assessmentIssuer sec) ++ " must serve written notice of determination.")),
    clause (made && !complete) False (.review "Check the issuing authority, addressee, writing, delivery method and service date.")],
   validOn postal "USPS deposit completes service immediately without extension.",
   validOn hand "Delivery to the recipient or authorized corporate summons designee completes service.",
   directRow (complete && portal) "Secure electronic service authorized.",
   directRow (complete && reasons.1) "Taxpayer requested secure electronic delivery.",
   directRow (complete && reasons.2) "Evidence of no mail at the record address and an email address previously provided.",
   validOn portal "Secure portal transmission completes service immediately without extension."]
structure IssuedDetermination where
  made : Bool
  notice : AssessmentDelivery
  deriving Repr, ToJson, FromJson
def assessmentNoticeRows (src : String) (q : IssuedDetermination) : Plan Effect :=
  ⟨src,determinationNotices src q.made q.notice⟩
def assessmentExample (asRecipient : RecipientPosition) : AssessmentDelivery :=
  ⟨.department,asRecipient,true,true,.electronic true true false false,⟨2025,4,15⟩⟩
theorem service_methods_differ :
    let q := assessmentExample .serviceUser
    assessmentServiceDay "41075" q = some ⟨2025,4,15⟩ ∧ assessmentServiceDay "40076" q = none ∧
    serviceDayBy "41075" {q with route := .electronic true false true false} = none ∧
    serviceDayBy "41075" {q with route := .electronic true false true true} = some q.day ∧
    serviceDayBy "41075" {q with route := .post true true false true true} = none ∧
    serviceDayBy "41075" {q with route := .hand false true true} = some q.day := by decide +kernel

structure RequiredService where
  requiredByProvision : Bool
  disallowedInWholeOrPart : Option Date
  statesDisallowance : Bool
  promptEstimateDeterminationAndPenalty : Bool
  notice : AssessmentDelivery
  deriving Repr, ToJson, FromJson
def denialServed (src ref : String) (q : RequiredService) :=
  let authority := if src == "41104" then Agency.department else .board
  q.statesDisallowance && q.notice.issuer == authority && q.notice.position == .claimant &&
    q.disallowedInWholeOrPart.any (fun d => d.valid && (serviceDayBy ref q.notice).any fun served =>
       d.stamp ≤ served.stamp && served.stamp ≤ (California.Statute.plusDays 30 d).stamp)
def linkedAssessmentNotice (src ref : String) (refund : Bool) (q : RequiredService) : Plan Effect :=
  let required := if refund then q.disallowedInWholeOrPart.isSome else q.requiredByProvision
  let day := serviceDayBy ref q.notice
  let timely := if refund then denialServed src ref q
    else day.isSome && (src != "6515" || (q.notice.issuer == .department && q.promptEstimateDeterminationAndPenalty))
  let due := (q.disallowedInWholeOrPart.filter Date.valid).map (California.Statute.plusDays 30)
  let action := if refund then "Notify claimant of complete or partial disallowance in 30 days."
    else if src == "6515" then "Department promptly gives written notice of estimate, determination and penalty."
    else "Serve notices required here in the manner of a deficiency determination."
  ⟨src,[[clause required False (.instruction (action ++ " Service under §" ++ ref ++ ".")),
    clause (required && refund && due.isSome) False (.deadline (due.getD q.notice.day)),
    clause (required && timely) False (.deadline q.notice.day),
    clause (required && !timely) False (.review "Check recipient, contents, route, timing and authority of notice.")]]⟩
def notifiedDenial : RequiredService :=
  ⟨true,some ⟨2025,3,16⟩,true,false,{assessmentExample .claimant with issuer := .board}⟩
theorem denial_deadline :
    denialServed "30365" "30206" notifiedDenial ∧
    !denialServed "30365" "30206" {notifiedDenial with statesDisallowance := false} ∧
    !denialServed "30365" "30206" {notifiedDenial with notice := {notifiedDenial.notice with day := ⟨2025,4,16⟩}} :=
  by decide +kernel
end TaxLaw.StateProcedureLaw
