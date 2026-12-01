import TaxLaw.CheckCaliforniaProtestDates

namespace TaxLaw.CheckCalifornia
open Lean California StatutoryCheck

structure ProtestRecord where
  notice : AdministrativeDates
  oralHearingRequestedInProtest : Bool
  /-- IDs can identify a fraction of an assessment if dealt with separately. -/
  portionsProtested : List String
  portionsDecided : List String
  deriving Repr, ToJson, FromJson

structure Reconsideration where
  mustReconsiderAssessment : Bool
  grantOralHearingToTaxpayerOrAuthorizedRepresentativesOutsideGov11400Chapter : Bool
  mayDecideInWholeOrPart : Bool
  continueUnderProtestUntilActedOn : List String
  deriving Repr, DecidableEq, ToJson

def remainingProtest (x : ProtestRecord) :=
  x.portionsProtested.filter (fun part => !x.portionsDecided.contains part)

def responseRun (x : ProtestRecord) : Outcome Reconsideration :=
  let valid := responseInTime x.notice
  recordWhen (x.notice.step == .protestNPA) (datesKnown x.notice) "Protest filing record"
    ⟨valid,valid && x.oralHearingRequestedInProtest,valid,if valid then remainingProtest x else []⟩

def responseLaw (x : ProtestRecord) : Outcome Reconsideration → Prop :=
  recordLaw (x.notice.step = .protestNPA) (verifiedDocketDays x.notice) "Protest filing record" fun r =>
    (r.mustReconsiderAssessment ↔ lodged x.notice) ∧
    (r.grantOralHearingToTaxpayerOrAuthorizedRepresentativesOutsideGov11400Chapter ↔
      x.oralHearingRequestedInProtest ∧ lodged x.notice) ∧
    (r.mayDecideInWholeOrPart ↔ lodged x.notice) ∧
    (lodged x.notice → r.continueUnderProtestUntilActedOn = x.portionsProtested.filter
      (fun part => decide (part ∉ x.portionsDecided))) ∧
    (¬lodged x.notice → r.continueUnderProtestUntilActedOn = [])

theorem response_agrees (x : ProtestRecord) (y : Outcome Reconsideration) :
    responseRun x = y ↔ responseLaw x y := by
  apply record_agrees
  · simp
  · exact docketDays_agree _
  · rintro ⟨p,h,a,rest⟩
    have left : remainingProtest x =
        x.portionsProtested.filter (fun part => decide (part ∉ x.portionsDecided)) := by
      unfold remainingProtest
      congr 1
    rw [Reconsideration.mk.injEq,← left,bool_equivalence _ p,bool_equivalence _ h,bool_equivalence _ a]
    simp only [Bool.and_eq_true,← lodged_agrees]
    grind

def reconsider : Rule := rule responseLaw responseRun response_agrees
  ⟨datedAppeal .protestNPA,true,["item A","item B"],["item B"]⟩

inductive PetitionResult where
  | petitionPending | denialOpinion (issued : Date) | dismissal (notificationSent : Date)
  | grantedInitialOpinionHeldInAbeyance
  deriving Repr, DecidableEq, ToJson, FromJson

structure AppealDetermination where
  appeal : AppealStep
  petition : AdministrativeDates
  disposition : PetitionResult
  deriving Repr, ToJson, FromJson

def finalityOn (x : AppealDetermination) : Option Date :=
  if responseInTime x.petition then
    match x.disposition with
    | .petitionPending | .grantedInitialOpinionHeldInAbeyance => none
    | .dismissal d => some d
    | .denialOpinion d => some (Statute.plusDays 30 d)
  else some (Statute.plusDays 30 x.petition.noticeSent)

def finalOn (x : AppealDetermination) (d : Date) : Prop :=
  (¬lodged x.petition ∧ d = Statute.plusDays 30 x.petition.noticeSent) ∨
  (lodged x.petition ∧ (x.disposition = .dismissal d ∨
    ∃ day, x.disposition = .denialOpinion day ∧ d = Statute.plusDays 30 day))

theorem finalOn_agrees (x : AppealDetermination) (d : Date) :
    finalityOn x = some d ↔ finalOn x d := by
  simp only [finalityOn,finalOn,← lodged_agrees]
  cases responseInTime x.petition <;> cases x.disposition <;> simp <;> grind

def crediblePetition (x : AppealDetermination) : Bool :=
  let earliest := x.petition.response.map (·.filed) |>.getD x.petition.noticeSent
  datesKnown x.petition && x.petition.step == .petitionForRehearing &&
    match x.disposition with
    | .denialOpinion d | .dismissal d => d.valid && d.stamp ≥ earliest.stamp
    | _ => true

def petitionRecord (x : AppealDetermination) : Prop :=
  x.petition.step = .petitionForRehearing ∧ verifiedDocketDays x.petition ∧
    ∀ d, (x.disposition = .denialOpinion d ∨ x.disposition = .dismissal d) →
      d.valid ∧ ((x.petition.response.map (·.filed)).getD x.petition.noticeSent).stamp ≤ d.stamp

theorem crediblePetition_agrees (x : AppealDetermination) :
    crediblePetition x = true ↔ petitionRecord x := by
  unfold crediblePetition petitionRecord
  cases x.disposition <;> simp [docketDays_agree] <;> grind

def finalityRun (a : AppealStep) (x : AppealDetermination) : Outcome (Option Date) :=
  recordWhen (x.appeal == a) (crediblePetition x) "Rehearing and opinion record"
    (finalityOn x)

def finalityLaw (a : AppealStep) (x : AppealDetermination) : Outcome (Option Date) → Prop :=
  recordLaw (x.appeal = a) (petitionRecord x) "Rehearing and opinion record" fun r =>
    ∀ d, r = some d ↔ finalOn x d

theorem finality_agrees (a : AppealStep) (x : AppealDetermination) (y : Outcome (Option Date)) :
    finalityRun a x = y ↔ finalityLaw a x y := by
  apply record_agrees
  · simp
  · exact crediblePetition_agrees _
  · intro r
    rw [option_iff_some]
    simp only [finalOn_agrees]

def heardOnAppeal (a : AppealStep) : AppealDetermination :=
  let petition : AdministrativeDates :=
    ⟨.petitionForRehearing,⟨2025,5,1⟩,none,.california,[],some ⟨⟨2025,5,21⟩,.ftb,.ota,true,[]⟩⟩
  ⟨a,petition,.denialOpinion ⟨2025,7,17⟩⟩

def otaFinality (a : AppealStep) : Rule :=
  rule (finalityLaw a) (finalityRun a) (finality_agrees a) (heardOnAppeal a)

theorem partial_protest_and_rehearing :
    responseRun ⟨datedAppeal .protestNPA,true,["a","b","c"],["b"]⟩ =
       .ordinary ⟨true,true,true,["a","c"]⟩ ∧
    finalityOn (heardOnAppeal .appealProtest) = some ⟨2025,8,16⟩ ∧
    finalityOn {heardOnAppeal .appealProtest with disposition := .grantedInitialOpinionHeldInAbeyance} =
       none := by decide +kernel

end TaxLaw.CheckCalifornia
