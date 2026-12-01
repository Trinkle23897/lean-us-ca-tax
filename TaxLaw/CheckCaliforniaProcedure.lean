import TaxLaw.StatutoryCheck

namespace TaxLaw.CheckCalifornia
open Lean StatutoryCheck

/-- Cases for a statute with an ordinary rule and an express exception. -/
def legalCases {E} (covered exception : Prop) (ordinary special : E) : Outcome E → Prop
  | .outside => ¬covered
  | .ordinary e => covered ∧ ¬exception ∧ e = ordinary
  | .special e => covered ∧ exception ∧ e = special
  | .needs _ => False

def resolveCases {E} (covered exception : Bool) (ordinary special : E) : Outcome E :=
  if !covered then .outside else if exception then .special special else .ordinary ordinary

theorem cases_agree {E} {p q : Prop} {a b : Bool} {r s : E}
    (hp : a = true ↔ p) (hq : b = true ↔ q) (y : Outcome E) :
    resolveCases a b r s = y ↔ legalCases p q r s y := by
  cases a <;> cases b <;> cases y <;> simp_all [resolveCases,legalCases,eq_comm]

inductive FilingUnit where
  | spousesJoint | registeredPartnersJoint | distinctReturns | otherJointOrGroup | single
  deriving Repr, DecidableEq, ToJson, FromJson

inductive Letter where
  | ftbProposedDeficiency | ftbFinalAssessment | ftbCollection | other
  deriving Repr, DecidableEq, ToJson, FromJson

structure JointLetter where
  notice : Letter
  filed : FilingUnit
  firstInformedFTBSeparateResidences : Bool
  secondInformedFTBSeparateResidences : Bool
  deriving Repr, ToJson, FromJson

inductive JointMail where
  | maySendOneJointNotice | mustMailDuplicateOriginalsToEachInstead
  deriving Repr, DecidableEq, ToJson

def jointRun (x : JointLetter) : Outcome JointMail :=
  let joint := [FilingUnit.spousesJoint,.registeredPartnersJoint].contains x.filed
  resolveCases (joint && x.notice == .ftbProposedDeficiency)
    (x.firstInformedFTBSeparateResidences || x.secondInformedFTBSeparateResidences)
    .maySendOneJointNotice .mustMailDuplicateOriginalsToEachInstead

def jointLaw (x : JointLetter) : Outcome JointMail → Prop :=
  legalCases (x.notice = .ftbProposedDeficiency ∧
    (x.filed = .spousesJoint ∨ x.filed = .registeredPartnersJoint))
    (x.firstInformedFTBSeparateResidences ∨ x.secondInformedFTBSeparateResidences)
    .maySendOneJointNotice .mustMailDuplicateOriginalsToEachInstead

theorem joint_agrees (x : JointLetter) (y : Outcome JointMail) : jointRun x = y ↔ jointLaw x y := by
  apply cases_agree
  · cases x.filed <;> simp
  · simp

def jointMail : Rule := rule jointLaw jointRun joint_agrees
  ⟨.ftbProposedDeficiency,.registeredPartnersJoint,false,true⟩

structure NoticeContents where
  notice : Letter
  givesReasons : Bool
  givesComputation : Bool
  givesLastProtestDayDeterminedByFTB : Bool
  deriving Repr, ToJson, FromJson

/-- Omission of the protest date alone does not invalidate a notice.
    The statute does not decide the effect of any other defect. -/
structure NoticeDuties where
  supplyReasons : Bool
  supplyComputation : Bool
  supplyProtestDeadline19041 : Bool
  omittedDateAloneInvalidates : Bool
  deriving Repr, DecidableEq, ToJson

def contentsRun (n : NoticeContents) : Outcome NoticeDuties :=
  if n.notice != .ftbProposedDeficiency then .outside
  else
    let gaps := NoticeDuties.mk (!n.givesReasons) (!n.givesComputation) (!n.givesLastProtestDayDeterminedByFTB) false
    if n.givesLastProtestDayDeterminedByFTB then .ordinary gaps else .special gaps

def requiredNotice (n : NoticeContents) (g : NoticeDuties) : Prop :=
  n.notice = .ftbProposedDeficiency ∧ g.supplyReasons ≠ n.givesReasons ∧
    g.supplyComputation ≠ n.givesComputation ∧ g.supplyProtestDeadline19041 ≠ n.givesLastProtestDayDeterminedByFTB ∧
    g.omittedDateAloneInvalidates = false

def contentsLaw (n : NoticeContents) : Outcome NoticeDuties → Prop
  | .outside => n.notice ≠ .ftbProposedDeficiency
  | .ordinary d => requiredNotice n d ∧ n.givesLastProtestDayDeterminedByFTB = true
  | .special d => requiredNotice n d ∧ n.givesLastProtestDayDeterminedByFTB = false
  | .needs _ => False

theorem contents_agrees (n : NoticeContents) (y : Outcome NoticeDuties) :
    contentsRun n = y ↔ contentsLaw n y := by
  cases y with
  | ordinary d | special d =>
    cases d
    rcases n with ⟨k,r,c,v⟩
    by_cases h : k = .ftbProposedDeficiency <;> cases v <;> cases r <;> cases c <;>
      simp [contentsRun,contentsLaw,requiredNotice,h]
  | needs _ | outside => simp [contentsRun,contentsLaw]; grind

def noticeContents : Rule :=
  rule contentsLaw contentsRun contents_agrees ⟨.ftbProposedDeficiency,true,true,false⟩

inductive RTCPart where
  | pit | pitAndCorporationAdministration | corporation | other
  deriving Repr, DecidableEq, ToJson, FromJson

inductive Incident where
  | interest | penalty | additionToTax | principal | other
  deriving Repr, DecidableEq, ToJson, FromJson

def ancillaryRun (x : RTCPart × Incident) : Outcome String :=
  if x.1 != .other && x.2 != .principal && x.2 != .other then
    .ordinary "May assess and collect this charge as a deficiency despite contrary provisions"
  else .outside

def ancillaryLaw (x : RTCPart × Incident) (y : Outcome String) : Prop :=
  let eligible := (x.1 = .pit ∨ x.1 = .pitAndCorporationAdministration ∨ x.1 = .corporation) ∧
    (x.2 = .interest ∨ x.2 = .penalty ∨ x.2 = .additionToTax)
  (¬eligible ∧ y = .outside) ∨
    (eligible ∧ y = .ordinary "May assess and collect this charge as a deficiency despite contrary provisions")

theorem ancillary_agrees (x : RTCPart × Incident) (y : Outcome String) :
    ancillaryRun x = y ↔ ancillaryLaw x y := by
  rcases x with ⟨p,c⟩
  cases p <;> cases c <;> simp [ancillaryRun,ancillaryLaw] <;> exact eq_comm

def ancillary : Rule := rule ancillaryLaw ancillaryRun ancillary_agrees (.pit,.interest)

theorem both_letters :
    jointRun ⟨.ftbProposedDeficiency,.spousesJoint,false,false⟩ = .ordinary .maySendOneJointNotice ∧
    jointRun ⟨.ftbProposedDeficiency,.spousesJoint,true,false⟩ = .special .mustMailDuplicateOriginalsToEachInstead ∧
    jointRun ⟨.ftbProposedDeficiency,.distinctReturns,true,true⟩ = .outside ∧
    contentsRun ⟨.ftbProposedDeficiency,true,false,false⟩ = .special ⟨false,true,true,false⟩ :=
  by decide +kernel

end TaxLaw.CheckCalifornia
