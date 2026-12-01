import TaxLaw.CheckCaliforniaService

namespace TaxLaw.CheckCalifornia
open Lean StatutoryCheck

inductive AssessmentSource where
  | articleOfSameChapter (number : Nat)
  | insuranceRTC (number : Nat)
  | other
  deriving Repr, DecidableEq, ToJson, FromJson

def petitionArticles (p : Account) : List AssessmentSource :=
  let a := AssessmentSource.articleOfSameChapter
  match p with
  | .motorFuel | .energy | .emergencyPhone => [a 3,a 4]
  | .insurance => [.insuranceRTC 12424,.insuranceRTC 12425]
  | .hazardous | .waste | .storage | .feeCollection => [a 2]
  | _ => [a 2,a 3]

def allowsDirectInterest (p : Account) : Bool :=
  [Account.sales,.alcohol,.timber,.hazardous,.waste,.oil,.storage,.feeCollection].contains p

structure RedeterminationRequest where
  account : Account
  source : AssessmentSource
  role : NoticeParty
  determinedAgainstApplicant : Bool
  directlyInterested : Bool
  challengesDirectorsHazardousWasteClassification : Bool
  effectiveServiceDay : Int
  /-- Number of consecutive statutory holidays, weekends included, starting
      on day 30. Zero if day 30 is a business day. -/
  daysClosedFromThirtiethDay : Nat
  deriving Repr, ToJson, FromJson

def entitled (p : Account) (x : RedeterminationRequest) : Bool :=
  let restricted := (p != .motorFuel || x.role == .fuelSupplier) &&
    (p != .useFuel || x.role == .fuelUser) &&
    (p != .insurance || x.role == .insurer || x.role == .surplusLineBroker)
  (petitionArticles p).contains x.source && restricted &&
    (x.determinedAgainstApplicant || (allowsDirectInterest p && x.directlyInterested))

def canPetition (p : Account) (x : RedeterminationRequest) : Prop :=
  (x.determinedAgainstApplicant ∨ (x.directlyInterested ∧
    p ∈ [Account.timber,.alcohol,.sales,.oil,.hazardous,.feeCollection,.storage,.waste])) ∧
  x.source ∈ petitionArticles p ∧ (p = .useFuel → x.role = .fuelUser) ∧
  (p = .motorFuel → x.role = .fuelSupplier) ∧
  (p = .insurance → x.role ∈ [NoticeParty.insurer,.surplusLineBroker])

theorem entitled_agrees (p : Account) (x : RedeterminationRequest) :
    entitled p x = true ↔ canPetition p x := by simp [entitled,allowsDirectInterest,canPetition]; grind

def petitionDeadline (x : RedeterminationRequest) : Int :=
  x.effectiveServiceDay + 30 + x.daysClosedFromThirtiethDay

inductive PetitionDisposition where
  | mustRefuseWasteClassificationAppealToDirector
  | rightToPetition (deadlineAndFinalityIfNone : Int)
      (writtenGroundsAndCorrectionWithSimultaneousCommissionerCopy : Bool)
      (thisSectionMakesDeficiencyPayableOnFinality : Bool)
  deriving Repr, DecidableEq, ToJson

def redeterminationRun (p : Account) (x : RedeterminationRequest) : Outcome PetitionDisposition :=
  if x.account != p then .outside
  else if p == .hazardous && x.challengesDirectorsHazardousWasteClassification then
    .special .mustRefuseWasteClassificationAppealToDirector
  else ordinaryWhen (entitled p x)
    (.rightToPetition (petitionDeadline x) (p == .insurance) (p == .insurance))

def redeterminationLaw (p : Account) (x : RedeterminationRequest) (y : Outcome PetitionDisposition) : Prop :=
  let refuse := x.challengesDirectorsHazardousWasteClassification ∧ p = .hazardous
  match y with
  | .outside => x.account ≠ p ∨ (¬refuse ∧ ¬canPetition p x)
  | .special .mustRefuseWasteClassificationAppealToDirector => x.account = p ∧ refuse
  | .ordinary (.rightToPetition d w pay) =>
      x.account = p ∧ ¬refuse ∧ canPetition p x ∧
      d - x.daysClosedFromThirtiethDay - x.effectiveServiceDay = 30 ∧
      (w ↔ p = .insurance) ∧ (pay ↔ p = .insurance)
  | _ => False

theorem redetermination_agrees (p : Account) (x : RedeterminationRequest) (y : Outcome PetitionDisposition) :
    redeterminationRun p x = y ↔ redeterminationLaw p x y := by
  cases y with
  | ordinary d | special d =>
    cases d <;> simp [redeterminationLaw,redeterminationRun,ordinaryWhen,← entitled_agrees,petitionDeadline] <;> grind
  | needs _ | outside => simp [redeterminationLaw,redeterminationRun,ordinaryWhen,← entitled_agrees]; grind

def petitionRequest (p : Account) : RedeterminationRequest :=
  let role := if p == .insurance then NoticeParty.insurer else (recipients p .deficiency).headD .other
  ⟨p,(petitionArticles p).headD .other,role,true,false,false,100,2⟩

def redetermination (p : Account) : Rule :=
  rule (redeterminationLaw p) (redeterminationRun p) (redetermination_agrees p) (petitionRequest p)

structure FiledPetition where
  request : RedeterminationRequest
  noticeIssuedDay : Int
  /-- Effective filing date on the docket, including a filing perfected
      by amendment or the applicable timely postmark rule. -/
  filedDay : Int
  oralHearingRequestedInPetition : Bool
  deriving Repr, ToJson, FromJson

structure HearingDuty where
  mustReconsider : Bool
  grantOralHearingWithTimeAndPlaceNoticeDays : Option Nat
  evidenceAndArgumentBeforeBoardOrRepresentative : Bool
  notifyCommissionerToo : Bool
  expresslyWritten : Bool
  noticeMethodUnderRTC : Option Nat
  mayContinueIfNecessary : Bool
  deriving Repr, DecidableEq, ToJson

def hearingRun (p : Account) (x : FiledPetition) : Outcome HearingDuty :=
  let q := x.request
  let requested := x.oralHearingRequestedInPetition
  let special := p == .insurance && requested
  let timing := x.noticeIssuedDay ≤ q.effectiveServiceDay && q.effectiveServiceDay ≤ x.filedDay && x.filedDay ≤ petitionDeadline q
  ordinaryWhen (p == q.account && entitled p q && !(p == .hazardous && q.challengesDirectorsHazardousWasteClassification)
    && timing)
    ⟨true, if requested then some (if special then 20 else 10) else none,special,special,
       requested && p == .emergencyPhone,
       if !requested then none else if p == .motorFuel then some 7671 else if p == .diesel then some 60173 else none,
       true⟩

def hearingLaw (p : Account) (x : FiledPetition) : Outcome HearingDuty → Prop :=
  let q := x.request
  let hearing := x.oralHearingRequestedInPetition
  effectLaw (x.filedDay - q.effectiveServiceDay ≤ 30 + (q.daysClosedFromThirtiethDay : Int) ∧
    x.noticeIssuedDay ≤ q.effectiveServiceDay ∧ q.effectiveServiceDay ≤ x.filedDay ∧ q.account = p ∧ canPetition p q ∧
    (q.challengesDirectorsHazardousWasteClassification → p ≠ .hazardous)) fun r =>
    r.mustReconsider ∧ r.mayContinueIfNecessary ∧
    (r.grantOralHearingWithTimeAndPlaceNoticeDays =
      if hearing then (if p = .insurance then some 20 else some 10) else none) ∧
    (r.notifyCommissionerToo ↔ hearing ∧ p = .insurance) ∧
    (r.evidenceAndArgumentBeforeBoardOrRepresentative ↔ hearing ∧ p = .insurance) ∧
    (r.expresslyWritten ↔ p = .emergencyPhone ∧ hearing) ∧
    (r.noticeMethodUnderRTC =
      if hearing ∧ p = .diesel then some 60173 else if hearing ∧ p = .motorFuel then some 7671 else none)

theorem hearing_agrees (p : Account) (x : FiledPetition) (y : Outcome HearingDuty) :
    hearingRun p x = y ↔ hearingLaw p x y := by
  apply effect_agrees
  · simp [entitled_agrees,petitionDeadline]; grind
  · rintro ⟨a,b,c,d,e,f,g⟩
    rw [HearingDuty.mk.injEq,bool_equivalence _ c,bool_equivalence _ d,bool_equivalence _ e]
    cases x.oralHearingRequestedInPetition <;> simp <;> grind

def hearing (p : Account) : Rule :=
  rule (hearingLaw p) (hearingRun p) (hearing_agrees p) ⟨petitionRequest p,100,132,true⟩

theorem holiday_and_hazardous_waste_classification :
    hearingRun .insurance ⟨petitionRequest .insurance,100,132,true⟩ =
      .ordinary ⟨true,some 20,true,true,false,none,true⟩ ∧
    hearingRun .sales ⟨petitionRequest .sales,90,95,true⟩ = .outside ∧
    hearingRun .insurance ⟨petitionRequest .insurance,100,133,true⟩ = .outside ∧
    redeterminationRun .hazardous
      { petitionRequest .hazardous with challengesDirectorsHazardousWasteClassification := true } =
      .special .mustRefuseWasteClassificationAppealToDirector := by decide +kernel

end TaxLaw.CheckCalifornia
