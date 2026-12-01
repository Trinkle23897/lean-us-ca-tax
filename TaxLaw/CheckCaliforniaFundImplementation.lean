import TaxLaw.CheckCaliforniaFundDuration
import TaxLaw.CheckCaliforniaReturnDesignations

namespace TaxLaw.CheckCalifornia
open Lean StatutoryCheck Checkoff California

structure EnactmentOrder where
  secretaryOfStateFiled : Date
  chapter : Nat
  deriving Repr, DecidableEq, ToJson, FromJson

structure WaitingCheckoff where
  requiresAnotherDesignationRemoved : Bool
  enactment : EnactmentOrder
  otherEligibleContingentEnactments : List EnactmentOrder
  designationsRemoved : Nat
  ftbFoundAdditionalSpace : Bool
  deriving Repr, ToJson, FromJson

def earlierAct (a b : EnactmentOrder) : Bool :=
  a.secretaryOfStateFiled.stamp < b.secretaryOfStateFiled.stamp ||
  (a.secretaryOfStateFiled == b.secretaryOfStateFiled && a.chapter < b.chapter)

def actPrecedes (a b : EnactmentOrder) : Prop :=
  (a.chapter < b.chapter ∧ a.secretaryOfStateFiled = b.secretaryOfStateFiled) ∨
   a.secretaryOfStateFiled.stamp < b.secretaryOfStateFiled.stamp

theorem earlierAct_agrees (a b : EnactmentOrder) : earlierAct a b = true ↔ actPrecedes a b := by
  simp [earlierAct,actPrecedes]
  grind

def countEarlier (x : WaitingCheckoff) :=
  (x.otherEligibleContingentEnactments.filter (earlierAct · x.enactment)).length

structure PriorityResult where
  allAtThisPriorityFitReplacements : Bool
  needTieResolutionWithinSameAct : Bool
  ftbMayAddUsingAdditionalSpace : Bool
  deriving Repr, DecidableEq, ToJson

def validEnactment (p : EnactmentOrder) : Bool := p.secretaryOfStateFiled.valid && 0 < p.chapter

def priorityRun (x : WaitingCheckoff) : Outcome PriorityResult :=
  let remaining := x.designationsRemoved - countEarlier x
  let same := x.otherEligibleContingentEnactments.count x.enactment
  recordWhen (x.requiresAnotherDesignationRemoved || x.ftbFoundAdditionalSpace)
    ((x.enactment :: x.otherEligibleContingentEnactments).all validEnactment)
    "Provide filing dates and chapter numbers."
    ⟨x.requiresAnotherDesignationRemoved && remaining > same,
     x.requiresAnotherDesignationRemoved && remaining > 0 && remaining ≤ same,x.ftbFoundAdditionalSpace⟩

def priorityLaw (x : WaitingCheckoff) : Outcome PriorityResult → Prop :=
  recordLaw (x.ftbFoundAdditionalSpace ∨ x.requiresAnotherDesignationRemoved)
    (∀ a ∈ (x.enactment :: x.otherEligibleContingentEnactments), a.chapter ≠ 0 ∧ a.secretaryOfStateFiled.valid)
    "Provide filing dates and chapter numbers." fun r =>
      let groupEnd := countEarlier x + x.otherEligibleContingentEnactments.count x.enactment + 1
      (r.allAtThisPriorityFitReplacements ↔ groupEnd ≤ x.designationsRemoved ∧ x.requiresAnotherDesignationRemoved) ∧
      (r.needTieResolutionWithinSameAct ↔ x.requiresAnotherDesignationRemoved ∧ countEarlier x < x.designationsRemoved ∧ x.designationsRemoved < groupEnd) ∧
      r.ftbMayAddUsingAdditionalSpace = x.ftbFoundAdditionalSpace

theorem priority_agrees (x : WaitingCheckoff) (y : Outcome PriorityResult) :
    priorityRun x = y ↔ priorityLaw x y := by
  unfold priorityRun priorityLaw
  simp only []
  apply record_agrees
  · simp [or_comm]
  · simp [validEnactment]; grind
  · rintro ⟨a,b,c⟩
    rw [PriorityResult.mk.injEq,bool_equivalence _ a,bool_equivalence _ b]
    simp; grind

structure ExpiringCheckoff where
  repealOn : Date
  specificLastFormTaxYear : Option Nat
  taxYear : Nat
  filed : Date
  timelyThrough : Date
  original : Bool
  designated : Nat
  deriving Repr, ToJson, FromJson

structure RepealImplementation where
  lastTaxYearOfInclusion : Nat
  fundContinuesThrough : Date
  continueOldLawTransferDisbursementAndFTBControllerCosts : Bool
  deriving Repr, DecidableEq, ToJson

def afterRepeal (x : ExpiringCheckoff) : Outcome RepealImplementation :=
  let prev := x.repealOn.year - 1
  recordWhen true (x.repealOn.valid && x.filed.valid && x.timelyThrough.valid)
    "Provide valid repeal, filing and due dates."
    ⟨x.specificLastFormTaxYear.getD prev, ⟨x.repealOn.year,12,31⟩,
     x.original && x.designated > 0 && x.taxYear == prev && x.filed.stamp ≤ x.timelyThrough.stamp⟩

def repealLaw (x : ExpiringCheckoff) : Outcome RepealImplementation → Prop :=
  recordLaw True (x.filed.valid ∧ x.timelyThrough.valid ∧ x.repealOn.valid)
    "Provide valid repeal, filing and due dates." fun r =>
    (x.specificLastFormTaxYear = none → r.lastTaxYearOfInclusion = x.repealOn.year - 1) ∧
    (∀ last, x.specificLastFormTaxYear = some last → r.lastTaxYearOfInclusion = last) ∧
    r.fundContinuesThrough = ⟨x.repealOn.year,12,31⟩ ∧
    (r.continueOldLawTransferDisbursementAndFTBControllerCosts ↔ x.filed.stamp ≤ x.timelyThrough.stamp ∧
      x.taxYear = x.repealOn.year - 1 ∧ x.designated ≠ 0 ∧ x.original)

theorem afterRepeal_agrees (x : ExpiringCheckoff) (y : Outcome RepealImplementation) :
    afterRepeal x = y ↔ repealLaw x y := by
  unfold afterRepeal repealLaw
  simp only []
  apply record_agrees
  · simp
  · simp; grind
  · rintro ⟨last,d,b⟩
    rw [RepealImplementation.mk.injEq,bool_equivalence _ b]
    cases x.specificLastFormTaxYear <;> simp <;> grind

inductive ImplementationTask where
  | timing (event : ExpiringCheckoff)
  | returns (f : Fund) (event : GiftReturn)
  | waiting (event : WaitingCheckoff)
  deriving Repr, ToJson, FromJson

inductive ImplementationAnswer where
  | timing (result : RepealImplementation)
  | returns (result : Donation)
  | waiting (result : PriorityResult)
  deriving Repr, DecidableEq, ToJson

def packageAnswer {E R} (wrap : E → R) : Outcome E → Outcome R
  | .outside => .outside
  | .needs m => .needs m
  | .ordinary a => .ordinary (wrap a)
  | .special a => .special (wrap a)

def implementationRun : ImplementationTask → Outcome ImplementationAnswer
  | .timing e => packageAnswer .timing (afterRepeal e)
  | .returns f e => packageAnswer .returns (donorRun f e)
  | .waiting e => packageAnswer .waiting (priorityRun e)

def implementationLaw (x : ImplementationTask) (y : Outcome ImplementationAnswer) : Prop :=
  match x with
  | .timing e => ∃ a, repealLaw e a ∧ packageAnswer .timing a = y
  | .returns f e => ∃ a, donorLaw f e a ∧ packageAnswer .returns a = y
  | .waiting e => ∃ a, priorityLaw e a ∧ packageAnswer .waiting a = y

theorem implementation_agrees (x : ImplementationTask) (y : Outcome ImplementationAnswer) :
    implementationRun x = y ↔ implementationLaw x y := by
  cases x <;> simp [implementationRun,implementationLaw,←afterRepeal_agrees,←donor_agrees,←priority_agrees]

def chapter3Implementation : Rule :=
  rule implementationLaw implementationRun implementation_agrees
    (.waiting ⟨true,⟨⟨2025,9,1⟩,10⟩,[⟨⟨2025,9,1⟩,11⟩],1,false⟩)

theorem smaller_chapter_priority :
    priorityRun ⟨true,⟨⟨2025,9,1⟩,10⟩,[⟨⟨2025,9,1⟩,11⟩],1,false⟩ = .ordinary ⟨true,false,false⟩ ∧
    priorityRun ⟨true,⟨⟨2025,9,1⟩,11⟩,[⟨⟨2025,9,1⟩,10⟩],1,true⟩ = .ordinary ⟨false,false,true⟩ := by decide +kernel

inductive GovernmentRecipient where
  | otherGovernment | ftb | controller | nongovernment
  deriving Repr, DecidableEq, ToJson, FromJson

inductive CheckoffAmendment where
  | creates | extends | neither
  deriving Repr, DecidableEq, ToJson, FromJson

structure AuthorizingAct where
  kind : CheckoffAmendment
  effective : Date
  calendarYearOfFirstAppearance : Nat
  expressInoperativeDate : Option Date
  expressRepealDate : Option Date
  recipient : GovernmentRecipient
  receivesAllocationForDesignationPurpose : Bool
  deriving Repr, ToJson, FromJson

structure GeneralDesignations where
  requiredNameWords : String
  continuousProgramAppropriationToRecipient : Bool
  recipientWebsiteReport : Option String
  scheduledInoperative : Option Date
  scheduledRepeal : Option Date
  generalMinimumReceivedPerYear : Nat
  firstGeneralMinimumYear : Nat
  deriving Repr, DecidableEq, ToJson

def granteeReport := "Publish the award process, amount spent on administration, and itemized awards including recipients."

/-- General rule. An article’s specific overrides are resolved in its own fund check. -/
def contributionRun (x : AuthorizingAct) : Outcome GeneralDesignations :=
  let admin := x.recipient == .otherGovernment && x.receivesAllocationForDesignationPurpose
  let auto := x.expressInoperativeDate.isNone && x.expressRepealDate.isNone
  let y := x.calendarYearOfFirstAppearance + 7
  recordWhen (x.kind != .neither && x.effective.stamp ≥ 20170102)
    (x.effective.valid && x.expressInoperativeDate.all Date.valid && x.expressRepealDate.all Date.valid)
    "Check the dates in the authorizing act."
    ⟨"voluntary tax contribution",admin,if admin then some granteeReport else none,
      if auto then some ⟨y,1,1⟩ else x.expressInoperativeDate,
      if auto then some ⟨y,12,1⟩ else x.expressRepealDate,250000,x.calendarYearOfFirstAppearance+2⟩

def contributionLaw (x : AuthorizingAct) : Outcome GeneralDesignations → Prop :=
  recordLaw (20170102 ≤ x.effective.stamp ∧ (x.kind = .creates ∨ x.kind = .extends))
    (x.effective.valid ∧ (∀ d, x.expressInoperativeDate = some d → d.valid) ∧
     (∀ d, x.expressRepealDate = some d → d.valid))
    "Check the dates in the authorizing act." fun r =>
    r.requiredNameWords = "voluntary tax contribution" ∧
    (r.continuousProgramAppropriationToRecipient ↔ x.receivesAllocationForDesignationPurpose ∧
      x.recipient ≠ .controller ∧ x.recipient ≠ .ftb ∧ x.recipient ≠ .nongovernment) ∧
    r.recipientWebsiteReport = (if r.continuousProgramAppropriationToRecipient then some granteeReport else none) ∧
    ((x.expressInoperativeDate = none ∧ x.expressRepealDate = none ∧
      r.scheduledInoperative = some ⟨x.calendarYearOfFirstAppearance+7,1,1⟩ ∧ r.scheduledRepeal = some ⟨x.calendarYearOfFirstAppearance+7,12,1⟩) ∨
     ((x.expressInoperativeDate ≠ none ∨ x.expressRepealDate ≠ none) ∧
      r.scheduledInoperative = x.expressInoperativeDate ∧ r.scheduledRepeal = x.expressRepealDate)) ∧
    r.firstGeneralMinimumYear = x.calendarYearOfFirstAppearance + 2 ∧ r.generalMinimumReceivedPerYear = 250000

theorem contribution_agrees (x : AuthorizingAct) (y : Outcome GeneralDesignations) :
    contributionRun x = y ↔ contributionLaw x y := by
  unfold contributionRun contributionLaw
  simp only []
  apply record_agrees
  · cases x.kind <;> simp
  · cases x.expressInoperativeDate <;> cases x.expressRepealDate <;> simp [and_assoc]
  · rintro ⟨name,approp,site,a,b,c,d⟩
    rw [GeneralDesignations.mk.injEq,bool_equivalence _ approp]
    cases x.recipient <;> simp <;> grind

def contributionDefaults : Rule :=
  rule contributionLaw contributionRun contribution_agrees
    ⟨.creates,⟨2026,1,1⟩,2025,none,none,.otherGovernment,true⟩

structure ThresholdTransition where
  appearedOn2016Chapter3Form : Bool
  minimumFor2017SetAsOfSeptember2016 : Option Nat
  wouldBeRemovedEvenWhenMinimumMet : Bool
  deriving Repr, ToJson, FromJson

structure TransitionalThresholds where
  calendar2017 : Nat
  calendar2018 : Nat
  deriving Repr, DecidableEq, ToJson

def transitionGiftRun (x : ThresholdTransition) : Outcome TransitionalThresholds :=
  ordinaryWhen (x.appearedOn2016Chapter3Form && !x.wouldBeRemovedEvenWhenMinimumMet &&
    x.minimumFor2017SetAsOfSeptember2016.isSome)
    ⟨0,max 250000 (x.minimumFor2017SetAsOfSeptember2016.getD 0)⟩

def transitionGiftLaw (x : ThresholdTransition) : Outcome TransitionalThresholds → Prop :=
  let old := x.minimumFor2017SetAsOfSeptember2016.getD 0
  effectLaw (x.minimumFor2017SetAsOfSeptember2016 ≠ none ∧ x.appearedOn2016Chapter3Form ∧
    ¬x.wouldBeRemovedEvenWhenMinimumMet) fun r =>
    r.calendar2017 = 0 ∧ 250000 ≤ r.calendar2018 ∧ old ≤ r.calendar2018 ∧
      (r.calendar2018 = old ∨ r.calendar2018 = 250000)

theorem transitionGift_agrees (x : ThresholdTransition) (y : Outcome TransitionalThresholds) :
    transitionGiftRun x = y ↔ transitionGiftLaw x y := by
  unfold transitionGiftRun transitionGiftLaw
  apply effect_agrees
  · cases x.minimumFor2017SetAsOfSeptember2016 <;> simp
  · rintro ⟨a,b⟩
    rw [TransitionalThresholds.mk.injEq]
    simp only []
    omega

def historicThreshold : Rule :=
  rule transitionGiftLaw transitionGiftRun transitionGift_agrees ⟨true,some 265000,false⟩

end TaxLaw.CheckCalifornia
