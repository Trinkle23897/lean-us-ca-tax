import TaxLaw.CheckCaliforniaProtestResponse
import TaxLaw.CheckCaliforniaAuditWork
import TaxLaw.CheckCaliforniaProhibitions

namespace TaxLaw.CheckCalifornia
open Lean StatutoryCheck California

structure ResidenceRecord where
  individual : Bool
  deficiencyBasedOnAllegedCaliforniaResidence : Bool
  taxYearsInNotices : List Nat
  protest : AdministrativeDates
  appeal : AdministrativeDates
  determination : Option AppealDetermination
  proposedOrActualCommencement : Date
  commencedAfterFinalityIfSameDay : Option Bool
  californiaSuperiorCourtCounty : Option String
  attorneyGeneralMaintainsOfficeInCourtCity : Bool
  againstFTB : Bool
  requestsResidenceDetermination : Bool
  yearsToDetermine : List Nat
  groundsPleaded : List String
  courtHolidays : List Date
  commenced : Bool
  remainsPending : Bool
  additionalBasesForTaxBeingCollected : List String
  collectionUnderJeopardyProvisions : Bool
  deriving Repr, ToJson, FromJson

def reviewFinal (x : ResidenceRecord) := x.determination.bind finalityOn
def residenceLast (x : ResidenceRecord) :=
  (reviewFinal x).bind (fun d => Returns.following (Statute.plusDays 60 d) x.courtHolidays)

def qualifyingProtest (x : ResidenceRecord) (today : Date) : Bool :=
  x.individual && x.deficiencyBasedOnAllegedCaliforniaResidence &&
    x.protest.step == .protestNPA && responseInTime x.protest &&
    x.appeal.step == .appealProtest && responseInTime x.appeal &&
    x.protest.response.any (fun r => r.filed.stamp ≤ x.appeal.noticeSent.stamp) &&
    x.appeal.response.any (fun r => r.filed.stamp ≤ today.stamp)

def residenceStanding (x : ResidenceRecord) (today : Date) : Prop :=
  lodged x.appeal ∧ lodged x.protest ∧ x.protest.step = .protestNPA ∧ x.appeal.step = .appealProtest ∧
  x.individual ∧ x.deficiencyBasedOnAllegedCaliforniaResidence ∧
    (∃ r, x.appeal.response = some r ∧ r.filed.stamp ≤ today.stamp) ∧
    (∃ r, x.protest.response = some r ∧ r.filed.stamp ≤ x.appeal.noticeSent.stamp)

theorem protestStanding_agrees (x : ResidenceRecord) (d : Date) :
    qualifyingProtest x d = true ↔ residenceStanding x d := by
  unfold qualifyingProtest residenceStanding
  cases x.appeal.response <;> cases x.protest.response <;> simp [lodged_agrees]; grind

/-- RTC §§19381 and 19388 are in the same article. Both venue tests apply. -/
def permittedResidenceCourt (x : ResidenceRecord) : Bool :=
  x.againstFTB && x.requestsResidenceDetermination && x.attorneyGeneralMaintainsOfficeInCourtCity &&
    x.californiaSuperiorCourtCounty.any (fun s => ["Los Angeles","Sacramento","San Francisco"].contains s) &&
    !x.yearsToDetermine.isEmpty && includesAll x.taxYearsInNotices x.yearsToDetermine &&
    x.groundsPleaded.any (fun s => !s.toList.all Char.isWhitespace) &&
    x.protest.response.any (fun r => includesAll r.grounds x.groundsPleaded)

def residenceCourt (x : ResidenceRecord) : Prop :=
  (x.californiaSuperiorCourtCounty = some "Sacramento" ∨ x.californiaSuperiorCourtCounty = some "Los Angeles" ∨
   x.californiaSuperiorCourtCounty = some "San Francisco") ∧ x.againstFTB ∧
    x.attorneyGeneralMaintainsOfficeInCourtCity ∧ x.requestsResidenceDetermination ∧
    (∃ s ∈ x.groundsPleaded, s.toList.all Char.isWhitespace = false) ∧
    x.yearsToDetermine ≠ [] ∧ (∀ y ∈ x.yearsToDetermine, y ∈ x.taxYearsInNotices) ∧
    ∃ r, x.protest.response = some r ∧ ∀ g ∈ x.groundsPleaded, g ∈ r.grounds

theorem residenceCourt_agrees (x : ResidenceRecord) :
    permittedResidenceCourt x = true ↔ residenceCourt x := by
  unfold permittedResidenceCourt residenceCourt
  cases x.californiaSuperiorCourtCounty <;> cases x.protest.response <;> simp [includesAll_iff]; grind

def correctAction (x : ResidenceRecord) (today : Date) : Bool :=
  qualifyingProtest x today && permittedResidenceCourt x &&
    (reviewFinal x).any (fun d => d.stamp < x.proposedOrActualCommencement.stamp ||
      (d == x.proposedOrActualCommencement && x.commencedAfterFinalityIfSameDay == some true)) &&
    (residenceLast x).any (fun d => x.proposedOrActualCommencement.stamp ≤ d.stamp)

def residenceAction (x : ResidenceRecord) (today : Date) : Prop :=
  residenceCourt x ∧ residenceStanding x today ∧
    ∃ start last, reviewFinal x = some start ∧ residenceLast x = some last ∧
      (start.stamp < x.proposedOrActualCommencement.stamp ∨
        (start = x.proposedOrActualCommencement ∧ x.commencedAfterFinalityIfSameDay = some true)) ∧
      x.proposedOrActualCommencement.stamp ≤ last.stamp

theorem correctAction_agrees (x : ResidenceRecord) (today : Date) :
    correctAction x today = true ↔ residenceAction x today := by
  unfold correctAction residenceAction
  cases reviewFinal x <;> cases residenceLast x <;> simp [protestStanding_agrees,residenceCourt_agrees]; grind

def holdCollection (x : ResidenceRecord) (today : Date) : Bool :=
  let beforeExpiry := (reviewFinal x).all (fun d => today.stamp ≤ (Statute.plusDays 60 d).stamp)
  let pending := x.commenced && x.proposedOrActualCommencement.stamp ≤ today.stamp &&
    x.remainsPending && correctAction x today
  qualifyingProtest x today && x.additionalBasesForTaxBeingCollected.isEmpty &&
    !x.collectionUnderJeopardyProvisions && (beforeExpiry || pending)

def collectionStay (x : ResidenceRecord) (today : Date) : Prop :=
  ¬x.collectionUnderJeopardyProvisions ∧ x.additionalBasesForTaxBeingCollected = [] ∧ residenceStanding x today ∧
    ((x.remainsPending ∧ x.commenced ∧ x.proposedOrActualCommencement.stamp ≤ today.stamp ∧ residenceAction x today) ∨
    ∀ d, reviewFinal x = some d → today.stamp ≤ (Statute.plusDays 60 d).stamp)

theorem stay_agrees (x : ResidenceRecord) (d : Date) : holdCollection x d = true ↔ collectionStay x d := by
  unfold holdCollection collectionStay
  cases reviewFinal x <;> simp [protestStanding_agrees,correctAction_agrees] <;> grind

def residenceDates (x : ResidenceRecord) : Bool :=
  datesKnown x.protest && datesKnown x.appeal && x.proposedOrActualCommencement.valid &&
    x.determination.all (fun d => d.appeal == .appealProtest && crediblePetition d &&
      x.appeal.response.any (fun a => a.filed.stamp ≤ d.petition.noticeSent.stamp)) &&
    ((reviewFinal x).isNone || (residenceLast x).isSome) &&
    (reviewFinal x != some x.proposedOrActualCommencement || x.commencedAfterFinalityIfSameDay.isSome)

structure ResidenceProcess where
  process : JudicialProcess
  asOf : Date
  dispute : Option ResidenceRecord
  deriving Repr, ToJson, FromJson

structure ResidenceEffect where
  generalInjunctionOrOtherRestraintBarred : Bool
  authorizedSeparateResidenceDetermination : Bool
  residenceOnlyCollectionStayed : Bool
  deriving Repr, DecidableEq, ToJson

def residenceSuitRun (x : ResidenceProcess) : Outcome ResidenceEffect :=
  let restrained := protectedPerson .stateAndOfficer x.process.defendant &&
    protectedActivity .assessmentOrCollection x.process
  recordWhen (x.process.account == .income && x.asOf.year == 2025)
    (x.asOf.valid && x.dispute.all residenceDates) "Protest, appeal, court action and calendar"
    ⟨restrained, x.dispute.any (fun r => correctAction r x.asOf),x.dispute.any (fun r => holdCollection r x.asOf)⟩

def residenceSuitLaw (x : ResidenceProcess) : Outcome ResidenceEffect → Prop :=
  recordLaw (x.process.account = .income ∧ x.asOf.year = 2025)
    (x.asOf.valid ∧ ∀ r, x.dispute = some r → residenceDates r) "Protest, appeal, court action and calendar"
    fun e =>
      (e.generalInjunctionOrOtherRestraintBarred ↔ x.process.conduct ∈ [Restraint.assessTax,.collectTax] ∧
        x.process.defendant ∈ [ProcessDefendant.state,.stateOfficer]) ∧
      (e.authorizedSeparateResidenceDetermination ↔ ∃ r, x.dispute = some r ∧ residenceAction r x.asOf) ∧
      (e.residenceOnlyCollectionStayed ↔ ∃ r, x.dispute = some r ∧ collectionStay r x.asOf)

theorem residenceSuit_agrees (x : ResidenceProcess) (y : Outcome ResidenceEffect) :
    residenceSuitRun x = y ↔ residenceSuitLaw x y := by
  apply record_agrees
  · simp
  · cases x.dispute <;> simp
  · rintro ⟨a,b,c⟩
    rw [ResidenceEffect.mk.injEq,bool_equivalence _ a,bool_equivalence _ b,bool_equivalence _ c]
    cases x.dispute <;> simp [protectedPerson,protectedActivity,correctAction_agrees,stay_agrees] <;> grind

def residenceCase : ResidenceRecord :=
  let p : AdministrativeDates :=
    ⟨.protestNPA,⟨2025,1,3⟩,none,.california,[],some ⟨⟨2025,1,10⟩,.taxpayer,.ftb,true,["domicile"]⟩⟩
  let a : AdministrativeDates :=
    ⟨.appealProtest,⟨2025,2,19⟩,none,.california,[],some ⟨⟨2025,3,9⟩,.taxpayer,.ota,true,["domicile"]⟩⟩
  ⟨true,true,[2022],p,a,some (heardOnAppeal .appealProtest),⟨2025,10,15⟩,none,some "Los Angeles",
    true,true,true,[2022],["domicile"],[],true,true,[],false⟩

def residenceLimitation : Rule :=
  rule residenceSuitLaw residenceSuitRun residenceSuit_agrees
    ⟨⟨.income,.stateOfficer,.collectTax,true,false⟩,⟨2025,11,21⟩,some residenceCase⟩

theorem pending_residence_and_jeopardy :
    let x := residenceCase
    let d : Date := ⟨2025,11,21⟩
    holdCollection x d = true ∧
    holdCollection {x with attorneyGeneralMaintainsOfficeInCourtCity := false} d = false ∧
    holdCollection {x with collectionUnderJeopardyProvisions := true} d = false ∧
    holdCollection {x with yearsToDetermine := [2021]} d = false ∧
    holdCollection {x with remainsPending := false} d = false ∧
    holdCollection {x with additionalBasesForTaxBeingCollected := ["source"]} d = false := by decide +kernel

theorem order_on_finality_date :
    let x := {residenceCase with proposedOrActualCommencement := (reviewFinal residenceCase).getD ⟨0,0,0⟩}
    let d : Date := ⟨2025,11,21⟩
    residenceDates x = false ∧
    holdCollection {x with commencedAfterFinalityIfSameDay := some false} d = false ∧
    holdCollection {x with commencedAfterFinalityIfSameDay := some true} d = true := by decide +kernel

end TaxLaw.CheckCalifornia
