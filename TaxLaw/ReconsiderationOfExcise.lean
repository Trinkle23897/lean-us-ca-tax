import TaxLaw.DeterminingExciseDeficiencies
namespace TaxLaw.StateProcedureLaw
open CodeConstructionLaw Lean
open California (Date)

-- Each proceeding is indexed by the first deficiency section of the part.
def missingSection : String → Option String
  | "6481" => some "6511" | "7670" => some "7660" | "8776" => some "8801"
  | "30201" => some "30221" | "32271" => some "32291" | "38411" => some "38421"
  | "40071" => some "40081" | "41070" => some "41080" | "46201" => some "46251"
  | "60310" => some "60301" | _ => none
def ordinaryAssessment (basis origin : String) :=
  origin == basis || missingSection basis == some origin || (basis == "43201" && origin == "43201.01") ||
    (basis == "6481" && origin == "6478") || (basis == "7670" && origin == "7659.7")
def jeopardySection : String → Option String
  | "30201" => some "30241" | "32271" => some "32311" | "38411" => some "38431"
  | "43201" => some "43350" | "45201" => some "45351" | "46201" => some "46301"
  | "50113" => some "50120.1" | "55061" => some "55101" | "60310" => some "60330"
  | "7670" => some "7698" | "8776" => some "8826" | "6481" => some "6536" | _ => none
def shortenedReview (basis origin : String) :=
  jeopardySection basis == some origin ||
    (basis == "60310" && ["60361","60361.5"].contains origin) ||
    (basis == "7670" && origin == "7726") ||
    (basis == "30201" && ["30173","30211"].contains origin)
def reviewableDetermination (basis origin : String) :=
  ordinaryAssessment basis origin || shortenedReview basis origin
def expeditedOffice (origin : String) : Agency :=
  if ["30211","30241","43350","45351","46301","50120.1","55101"].contains origin then .department else .board
def depositOnFiling (basis : String) :=
  ["30201","60310","7670","8776"].contains basis
def reviewNoticeSection (basis origin : String) :=
  match basis with
  | "6481" => "6486" | "7670" => "7671" | "8776" => "8781"
  | "30201" => "30206" | "38411" => "38416" | "40071" => "40076"
  | "41070" => "41075" | "46201" => "46202" | "60310" => "60311"
  | "43201" => if origin == "43201.01" then origin else basis
  | _ => basis
def admitsDirectInterest (basis : String) :=
  ["6481","32271","38411","43201","45201","46201","50113","55061"].contains basis
def hearingOffice (basis : String) : Agency := if basis == "41070" then .department else .board
def orderOffice (basis : String) : Agency :=
  if ["30201","41070","8776"].contains basis then .department else .board

structure ReviewSecurity where
  filedWith : Agency
  requiredCents : Nat
  deliveredCents : Nat
  acceptedForm : Bool
  heldBy : Agency
  depositedOn : Option Date
  depositedAtFilingTime : Bool
  deriving Repr, ToJson, FromJson
structure ReviewPetition where
  originalSection : String
  served : AssessmentDelivery
  againstPetitioner : Bool
  directlyInterested : Bool
  challengesDirectorWasteClassification : Bool
  filed : Option Date
  written : Bool
  specificGrounds : Bool
  amendment : Option Date
  otherTimelyPetition : Bool
  oralRequestInPetition : Bool
  hearingDay : Option Date
  hearingNotice : Option AssessmentDelivery
  givesTimeAndPlace : Bool
  dieselNoticesAddressedAccordingToBoardRecords : Bool
  continuationNecessary : Bool
  orderIssued : Option Date
  orderNotice : Option AssessmentDelivery
  security : Option ReviewSecurity
  deriving Repr, ToJson, FromJson
def hasStanding (basis : String) (q : ReviewPetition) :=
  let principal := q.againstPetitioner &&
    (basis != "7670" || q.served.position == .motorFuelSupplier) &&
    (basis != "8776" || q.served.position == .fuelUser)
  (ordinaryAssessment basis q.originalSection && (principal || (admitsDirectInterest basis && q.directlyInterested))) ||
    (shortenedReview basis q.originalSection && principal)
def toWasteDirector (basis : String) (q : ReviewPetition) :=
  basis == "43201" && reviewableDetermination basis q.originalSection && q.challengesDirectorWasteClassification
def originalOffice (basis origin : String) :=
  let ref := reviewNoticeSection basis origin
  if shortenedReview basis origin then (if basis == "43201" then Agency.department else .board)
  else if ["7660","60301"].contains origin then .board else assessmentIssuer ref
def petitionLimit (basis : String) (q : ReviewPetition) : Option Date := do
  let ref := reviewNoticeSection basis q.originalSection
  guard (hasStanding basis q && q.served.issuer == originalOffice basis q.originalSection)
  guard (q.originalSection != basis || !q.againstPetitioner || assessmentRecipient ref q.served.position)
  let day ← serviceDayBy ref q.served
  return California.Statute.plusDays (if shortenedReview basis q.originalSection then 10 else 30) day
def securityOnTime (basis : String) (q : ReviewPetition) :=
  let office := expeditedOffice q.originalSection
  q.security.any fun s =>
    let sufficient := s.acceptedForm && s.deliveredCents ≥ s.requiredCents && s.heldBy == office
    let within := s.depositedOn.any fun d => d.valid && q.served.day.stamp ≤ d.stamp &&
        (petitionLimit basis q).any (fun last => d.stamp ≤ last.stamp) &&
        (!depositOnFiling basis || (some d == q.filed && s.depositedAtFilingTime))
    s.filedWith == office && (s.requiredCents == 0 || (sufficient && within))
def petitionWithinTime (basis : String) (q : ReviewPetition) :=
  q.filed.any fun d => d.valid && q.served.day.stamp ≤ d.stamp &&
    (petitionLimit basis q).any (fun last => d.stamp ≤ last.stamp)
def timelyProperPetition (basis : String) (q : ReviewPetition) :=
  petitionWithinTime basis q && q.written && q.specificGrounds && !toWasteDirector basis q &&
     (!shortenedReview basis q.originalSection || securityOnTime basis q)
def furtherGrounds (q : ReviewPetition) :=
  q.amendment.any fun day => day.valid && q.filed.any (fun first => first.valid && first.stamp ≤ day.stamp) &&
    q.orderIssued.all (fun order => order.valid && day.stamp < order.stamp)
def reconsiderationNoticeDay (basis : String) (q : ReviewPetition)
    (issuer : Agency) (notice : AssessmentDelivery) : Option Date := do
  guard (notice.issuer == issuer && (basis != "60310" || q.dieselNoticesAddressedAccordingToBoardRecords))
  serviceDayBy (reviewNoticeSection basis q.originalSection) notice
def earliestOralHearing (basis : String) (q : ReviewPetition) : Option Date := do
  guard (timelyProperPetition basis q && q.oralRequestInPetition && q.givesTimeAndPlace)
  let n ← q.hearingNotice
  let sent ← reconsiderationNoticeDay basis q (hearingOffice basis) n
  guard (q.filed.any (·.stamp ≤ sent.stamp))
  return California.Statute.plusDays 10 sent
def finalAfterOrder (basis : String) (q : ReviewPetition) : Option Date := do
  guard (hasStanding basis q && !toWasteDirector basis q)
  let issued ← q.orderIssued
  guard (issued.valid && q.filed.any (fun d => d.valid && d.stamp ≤ issued.stamp))
  let delivery ← q.orderNotice
  let day ← reconsiderationNoticeDay basis q (orderOffice basis) delivery
  guard (issued.stamp ≤ day.stamp)
  return California.Statute.plusDays 30 day
def redeterminationFinal (basis : String) (q : ReviewPetition) : Option Date := do
  guard (!q.otherTimelyPetition && q.filed.all Date.valid)
  let limit ← petitionLimit basis q
  if petitionWithinTime basis q then
    guard (timelyProperPetition basis q)
    finalAfterOrder basis q
  else
    guard (q.filed.all (fun d => limit.stamp < d.stamp) && q.orderIssued.isNone && q.orderNotice.isNone)
    return limit
def reviewWindowRows (src basis : String) (q : ReviewPetition) : Plan Effect :=
  let allowed := ordinaryAssessment basis q.originalSection && hasStanding basis q && !toWasteDirector basis q
  let last := petitionLimit basis q
  let timely := petitionWithinTime basis q
  let window := [clause allowed False (Effect.instruction "May petition within 30 days of notice."),
     clause (allowed && last.isSome) False (.deadline (last.getD q.served.day)),
     clause (allowed && timely) False (.instruction "Petition filed within the service period."),
     clause (allowed && !timely && (redeterminationFinal basis q).isSome) False
         (.instruction "Determination becomes final at expiration if no timely petition is filed."),
     clause (allowed && (last.isNone || !q.filed.all Date.valid)) False (.review "Verify service and filing dates.")]
  ⟨src,if src == "43301" then [window,directRow (toWasteDirector basis q)
     "Board must decline a petition based on an erroneous hazardous or extremely hazardous classification. Appeal the classification to the director."]
    else [window]⟩
def petitionContentRows (src basis : String) (q : ReviewPetition) : Plan Effect :=
  let covered := reviewableDetermination basis q.originalSection && q.filed.isSome
  let proper := q.written && q.specificGrounds
  ⟨src,[[clause covered False (.instruction "Submit the petition in writing with specific grounds."),
    clause (covered && !proper) False (.review "Verify written form and specific grounds."),
    clause (covered && furtherGrounds q) False (.instruction "Amendment to add grounds permitted before the date of the order or decision."),
    clause (covered && q.amendment.isSome && !furtherGrounds q) False (.review "Check amendment against the order date.")]]⟩
def administrativeHearingRows (src basis : String) (q : ReviewPetition) : Plan Effect :=
  let required := timelyProperPetition basis q
  let oral := required && q.oralRequestInPetition
  let first := earliestOralHearing basis q
  let ready := first.any (fun d => q.hearingDay.any (fun h => h.valid && d.stamp ≤ h.stamp))
  let manner := if basis == "60310" then " Service under §60173." else if basis == "7670" then " Service under §7671." else ""
  ⟨src,[[clause required False (.instruction (agencyName (hearingOffice basis) ++ " must reconsider the determination.")),
     clause oral False (.instruction ("Grant an oral hearing with 10 days of notice stating time and place." ++ manner)),
     clause (oral && basis == "41070") False (.instruction "Written notice required."),
     clause first.isSome False (.deadline (first.getD q.served.day)),
     clause (oral && !ready) False (.review "Schedule the hearing and verify content, service and notice period."),
     clause (required && (oral || q.hearingDay.isSome) && q.continuationNecessary) False
       (.instruction "May continue the hearing as necessary.")]]⟩
def petitionOrderRows (src basis : String) (q : ReviewPetition) : Plan Effect :=
  let through := finalAfterOrder basis q
  ⟨src,[[clause through.isSome False (.instruction ("Order of the " ++ agencyName (orderOffice basis) ++ " becomes final 30 days after service.")),
    clause through.isSome False (.deadline (through.getD q.served.day)),
    clause (reviewableDetermination basis q.originalSection && q.orderIssued.isSome && through.isNone) False
       (.review "Confirm petition, order and service of decision.")]]⟩
def reviewExample (basis : String) : ReviewPetition :=
  let ref := reviewNoticeSection basis basis
  let role := match basis with
     | "6481" => RecipientPosition.retailer | "40071" => .electricUtility | "41070" => .serviceSupplier
     | "7670" => .motorFuelSupplier | "8776" => .fuelUser | "45201" | "46201" | "50113" | "55061" => .feePayer
     | _ => .taxpayer
  let delivery := {assessmentExample role with issuer := assessmentIssuer ref}
  let hearing := {delivery with issuer := hearingOffice basis, day := ⟨2025,6,2⟩}
  let order := {delivery with issuer := orderOffice basis, day := ⟨2025,6,16⟩}
  ⟨basis,delivery,true,false,false,some ⟨2025,5,15⟩,true,true,some ⟨2025,6,12⟩,false,
    true,some ⟨2025,6,12⟩,some hearing,true,true,false,some ⟨2025,6,13⟩,some order,none⟩
theorem review_standing_and_filing :
    let q := reviewExample "6481"
    hasStanding "6481" {q with againstPetitioner := false, directlyInterested := true} ∧
    !hasStanding "40071" {reviewExample "40071" with againstPetitioner := false, directlyInterested := true} ∧
    timelyProperPetition "6481" q ∧ !timelyProperPetition "6481" {q with filed := some ⟨2025,5,16⟩} ∧
    !timelyProperPetition "43201" {reviewExample "43201" with challengesDirectorWasteClassification := true} :=
  by decide +kernel
theorem before_order_and_after_service :
    let q := reviewExample "60310"
    furtherGrounds q ∧ !furtherGrounds {q with amendment := q.orderIssued} ∧
    earliestOralHearing "60310" q = some ⟨2025,6,12⟩ ∧
    earliestOralHearing "60310" {q with dieselNoticesAddressedAccordingToBoardRecords := false} = none ∧
    redeterminationFinal "60310" q = some ⟨2025,7,16⟩ ∧
    redeterminationFinal "60310" {q with filed := none, orderIssued := none, orderNotice := none} = some ⟨2025,5,15⟩ :=
  by decide +kernel
end TaxLaw.StateProcedureLaw
