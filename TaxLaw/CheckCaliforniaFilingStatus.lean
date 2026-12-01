import TaxLaw.CheckCaliforniaDeficiencyService
import TaxLaw.BusinessDays

namespace TaxLaw.CheckCalifornia
open Lean StatutoryCheck California

inductive Relation where
  | unmarried | married | registeredPartners | decreeOfLegalSeparation | estateOrEntity
  deriving Repr, DecidableEq, ToJson, FromJson

inductive ReturnStatus where
  | single | joint | separate | headOfHousehold | qualifyingSurvivor
  deriving Repr, DecidableEq, ToJson, FromJson

inductive ResidencePeriod where
  | allYear | partYear | noPart
  deriving Repr, DecidableEq, ToJson, FromJson

structure ReturnParty where
  periodStart : Date
  periodEnd : Date
  separateReturnDue : Date
  fractionalYearUnder443a : Bool
  diedByJointFiling : Bool
  yearEndedAtDeath : Bool
  survivorRepartneredBeforeYearEnd : Bool
  activeArmedForcesOrAuxiliaryDuringYear : Bool
  residence : ResidencePeriod
  californiaSourceIncomeIncludingCommunityShare : Bool
  deriving Repr, ToJson, FromJson

def validParty (p : ReturnParty) :=
  p.periodStart.valid && p.periodEnd.valid && p.separateReturnDue.valid &&
  p.periodStart.stamp ≤ p.periodEnd.stamp && (!p.yearEndedAtDeath || p.diedByJointFiling)

def couples (r : Relation) : Bool := r == .married || r == .registeredPartners
def jointYears (a b : ReturnParty) : Bool :=
  a.periodStart == b.periodStart &&
  (a.periodEnd == b.periodEnd ||
   ((a.yearEndedAtDeath || b.yearEndedAtDeath) &&
     !(a.survivorRepartneredBeforeYearEnd || b.survivorRepartneredBeforeYearEnd ||
       a.fractionalYearUnder443a || b.fractionalYearUnder443a)))

def compatibleYears (a b : ReturnParty) : Prop :=
  (a.periodStart = b.periodStart ∧ a.periodEnd = b.periodEnd) ∨
  (a.periodStart = b.periodStart ∧ (a.yearEndedAtDeath ∨ b.yearEndedAtDeath) ∧
    a.fractionalYearUnder443a = false ∧ b.fractionalYearUnder443a = false ∧
    a.survivorRepartneredBeforeYearEnd = false ∧ b.survivorRepartneredBeforeYearEnd = false)

theorem jointYears_agrees (a b : ReturnParty) :
    jointYears a b = true ↔ compatibleYears a b := by
  simp [jointYears,compatibleYears]; grind

def separateGround (p : ReturnParty) : Bool :=
  p.activeArmedForcesOrAuxiliaryDuringYear ||
  (p.residence == .noPart && !p.californiaSourceIncomeIncludingCommunityShare)

def exceptionsC (a b : ReturnParty) : Prop :=
  a.activeArmedForcesOrAuxiliaryDuringYear ∨ b.activeArmedForcesOrAuxiliaryDuringYear ∨
  (a.residence = .noPart ∧ a.californiaSourceIncomeIncludingCommunityShare = false) ∨
  (b.residence = .noPart ∧ b.californiaSourceIncomeIncludingCommunityShare = false)

theorem separateGround_agrees (a b : ReturnParty) :
    (separateGround a || separateGround b) = true ↔ exceptionsC a b := by
  simp [separateGround,exceptionsC]; grind

structure StatusElection where
  relationAtCloseOrDeath : Relation
  taxpayer : ReturnParty
  partner : ReturnParty
  requiredFederal : Bool
  actualFederalStatusSameYear : Option ReturnStatus
  federallyEligibleIfRequired : List ReturnStatus
  registeredAtCloseButFederalJointProhibited : Bool
  headOfHouseholdUnderSeparateSpouseTests : Bool
  proposed : ReturnStatus
  proposedDay : Date
  priorStateJointForSameYear : Bool
  ftbDeterminedFederalStatusIncorrect : Bool
  deriving Repr, ToJson, FromJson

def partnersD (x : StatusElection) :=
  x.relationAtCloseOrDeath == .registeredPartners && x.registeredAtCloseButFederalJointProhibited

def qualifiesC (x : StatusElection) :=
  couples x.relationAtCloseOrDeath && (separateGround x.taxpayer || separateGround x.partner)

def separateSpouseForm (x : StatusElection) :=
  x.proposed == .separate || (x.proposed == .headOfHousehold && x.headOfHouseholdUnderSeparateSpouseTests &&
    (!x.requiredFederal || x.actualFederalStatusSameYear == some .headOfHousehold))

def statusAllowed (x : StatusElection) : Bool :=
  let ordinary := if x.requiredFederal then x.actualFederalStatusSameYear == some x.proposed
                  else x.federallyEligibleIfRequired.contains x.proposed
  let fits := if partnersD x then x.proposed == .joint || separateSpouseForm x
              else ordinary || (qualifiesC x && separateSpouseForm x)
  let joint := x.proposed == .joint
  let afterLast := x.proposedDay.stamp > min x.taxpayer.separateReturnDue.stamp x.partner.separateReturnDue.stamp
  fits && (!joint || (couples x.relationAtCloseOrDeath && jointYears x.taxpayer x.partner)) &&
    (joint || !x.priorStateJointForSameYear || !afterLast || qualifiesC x)

def permissibleStatus (x : StatusElection) : Prop :=
  let couple := x.relationAtCloseOrDeath = .married ∨ x.relationAtCloseOrDeath = .registeredPartners
  let c := couple ∧ exceptionsC x.taxpayer x.partner
  let d := x.relationAtCloseOrDeath = .registeredPartners ∧ x.registeredAtCloseButFederalJointProhibited
  let separate := x.proposed = .separate ∨ (x.proposed = .headOfHousehold ∧
    x.headOfHouseholdUnderSeparateSpouseTests ∧
    (x.requiredFederal = false ∨ x.actualFederalStatusSameYear = some .headOfHousehold))
  (x.proposed = .joint → couple ∧ compatibleYears x.taxpayer x.partner) ∧
  (x.priorStateJointForSameYear → x.proposed ≠ .joint → ¬c →
    x.proposedDay.stamp ≤ x.taxpayer.separateReturnDue.stamp ∧ x.proposedDay.stamp ≤ x.partner.separateReturnDue.stamp) ∧
  (d → x.proposed = .joint ∨ separate) ∧
  (¬d → (c ∧ separate) ∨
    (x.requiredFederal ∧ x.actualFederalStatusSameYear = some x.proposed) ∨
    (x.requiredFederal = false ∧ x.proposed ∈ x.federallyEligibleIfRequired))

theorem statusAllowed_agrees (x : StatusElection) :
    statusAllowed x = true ↔ permissibleStatus x := by
  unfold statusAllowed
  have grounds := separateGround_agrees x.taxpayer x.partner
  simp at grounds
  cases h : x.requiredFederal <;> cases r : partnersD x <;>
    simp [permissibleStatus,qualifiesC,separateSpouseForm,couples,jointYears_agrees,
      grounds,partnersD,h] at * <;> grind

structure StatusEffect where
  compliesWithStatusSelection : Bool
  jointMustUseForm540NR : Bool
  applySpouseSeparateReturnLimitations : Bool
  ftbMayReviseUnder19033 : Bool
  deriving Repr, DecidableEq, ToJson

def statusEffect (x : StatusElection) : StatusEffect :=
  let ok := statusAllowed x
  ⟨ok,ok && x.proposed == .joint &&
      (x.taxpayer.residence != .allYear || x.partner.residence != .allYear),
    ok && x.relationAtCloseOrDeath == .registeredPartners && x.proposed != .joint,
    x.ftbDeterminedFederalStatusIncorrect && x.actualFederalStatusSameYear.isSome⟩

def describesStatus (x : StatusElection) (r : StatusEffect) : Prop :=
  (r.compliesWithStatusSelection = true ↔ permissibleStatus x) ∧
  (r.jointMustUseForm540NR = true ↔ permissibleStatus x ∧ x.proposed = .joint ∧
     (x.partner.residence ≠ .allYear ∨ x.taxpayer.residence ≠ .allYear)) ∧
  (r.applySpouseSeparateReturnLimitations = true ↔ permissibleStatus x ∧ x.proposed ≠ .joint ∧
     x.relationAtCloseOrDeath = .registeredPartners) ∧
  (r.ftbMayReviseUnder19033 = true ↔ x.actualFederalStatusSameYear.isSome ∧ x.ftbDeterminedFederalStatusIncorrect)

theorem statusEffect_agrees (x : StatusElection) (r : StatusEffect) :
    statusEffect x = r ↔ describesStatus x r := by
  rcases r with ⟨a,b,c,d⟩
  unfold statusEffect
  rw [StatusEffect.mk.injEq,bool_equivalence _ a,bool_equivalence _ b,
    bool_equivalence _ c,bool_equivalence _ d]
  simp [describesStatus,statusAllowed_agrees,and_assoc,and_comm,and_left_comm,or_comm]

def calendarParty : ReturnParty :=
  ⟨⟨2025,1,1⟩,⟨2025,12,31⟩,⟨2026,4,15⟩,false,false,false,false,false,.allYear,true⟩

def splitStatus : StatusElection :=
  ⟨.married,calendarParty,
    {calendarParty with residence := .noPart,californiaSourceIncomeIncludingCommunityShare := false},
    true,some .joint,[],false,false,.separate,⟨2026,4,16⟩,true,false⟩

theorem full_year_exception_requires_no_source :
    statusAllowed splitStatus = true ∧
    statusAllowed {splitStatus with partner := {splitStatus.partner with californiaSourceIncomeIncludingCommunityShare := true}} = false ∧
    statusAllowed {splitStatus with partner := {splitStatus.partner with residence := .partYear}} = false ∧
    (statusEffect {splitStatus with proposed := .joint}).jointMustUseForm540NR = true := by decide +kernel

structure EstateHistory where
  decedentPersonallyMadeReturn : Bool
  executorOrAdministratorAppointed : Option Date
  sameDayAppointmentFollowedJoint : Bool
  survivorActuallyMadeJointForBoth : Bool
  representativeMadeSeparateForSameYear : Option Date
  holidays : List Date
  deriving Repr, ToJson, FromJson

def afterJoint (day : Date) (e : EstateHistory) (a : Date) :=
  day.stamp < a.stamp || (day == a && e.sameDayAppointmentFollowedJoint)

def survivorAuthority (day due : Date) (e : EstateHistory) : Bool :=
  !e.decedentPersonallyMadeReturn &&
    e.executorOrAdministratorAppointed.all (fun a => due.stamp ≤ a.stamp && afterJoint day e a)

def survivorPermitted (day due : Date) (e : EstateHistory) : Prop :=
  e.decedentPersonallyMadeReturn = false ∧
  ∀ a, e.executorOrAdministratorAppointed = some a →
    (day.stamp < a.stamp ∨ (day = a ∧ e.sameDayAppointmentFollowedJoint)) ∧ due.stamp ≤ a.stamp

theorem authority_agrees (day due : Date) (e : EstateHistory) :
    survivorAuthority day due e = true ↔ survivorPermitted day due e := by
  cases h : e.executorOrAdministratorAppointed <;>
    simp [survivorAuthority,survivorPermitted,h,afterJoint,and_comm]

def lastWorkingDay (d : Date) (n : Nat) (holidays : List Date) :=
  Returns.following (Procedure.months d n) holidays

def disaffirmanceLimit (due : Date) (e : EstateHistory) :=
  (lastWorkingDay due 12 e.holidays).getD (Procedure.months due 12)

def disaffirms (due : Date) (e : EstateHistory) : Bool :=
  e.survivorActuallyMadeJointForBoth &&
  e.executorOrAdministratorAppointed.any fun appointed =>
    e.representativeMadeSeparateForSameYear.any fun d =>
      appointed.stamp ≤ d.stamp && d.stamp ≤ (disaffirmanceLimit due e).stamp

def repudiation (due : Date) (e : EstateHistory) : Prop :=
  ∃ a d, e.executorOrAdministratorAppointed = some a ∧ e.survivorActuallyMadeJointForBoth ∧
    e.representativeMadeSeparateForSameYear = some d ∧ a.stamp ≤ d.stamp ∧
    d.stamp ≤ (disaffirmanceLimit due e).stamp

theorem disaffirms_agrees (due : Date) (e : EstateHistory) :
    disaffirms due e = true ↔ repudiation due e := by
  cases h : e.executorOrAdministratorAppointed <;>
    cases s : e.representativeMadeSeparateForSameYear <;>
    simp [disaffirms,repudiation,h,s]

inductive Maker where
  | noJoint | noDecedent | executorOrAdministratorForEachDecedent
  | survivorMaySignForBoth (lastDisaffirmanceDay : Date)
  | survivorReturnDeemedSeparate
  deriving Repr, DecidableEq, ToJson

def overriddenJoint (day due : Date) (e : EstateHistory) :=
  !e.decedentPersonallyMadeReturn && disaffirms due e &&
    e.executorOrAdministratorAppointed.any (afterJoint day e)

def supplanted (day due : Date) (e : EstateHistory) : Prop :=
  repudiation due e ∧ e.decedentPersonallyMadeReturn = false ∧
    ∃ a, e.executorOrAdministratorAppointed = some a ∧
      (day.stamp < a.stamp ∨ (day = a ∧ e.sameDayAppointmentFollowedJoint))

theorem overriddenJoint_agrees (day due : Date) (e : EstateHistory) :
    overriddenJoint day due e = true ↔ supplanted day due e := by
  cases h : e.executorOrAdministratorAppointed <;>
    simp [overriddenJoint,supplanted,disaffirms_agrees,h,afterJoint]; grind

/-- Authority to make a return alone and the treatment of a return already
    made alone are different questions when a later appointee acts. -/
def oneDecedent (day due : Date) (e : EstateHistory) : Maker :=
  if overriddenJoint day due e then .survivorReturnDeemedSeparate
  else if survivorAuthority day due e then .survivorMaySignForBoth (disaffirmanceLimit due e)
  else .executorOrAdministratorForEachDecedent

def oneDecedentLaw (day due : Date) (e : EstateHistory) (m : Maker) : Prop :=
  (supplanted day due e ∧ m = .survivorReturnDeemedSeparate) ∨
  (¬supplanted day due e ∧
    ((survivorPermitted day due e ∧ m = .survivorMaySignForBoth (disaffirmanceLimit due e)) ∨
     (¬survivorPermitted day due e ∧ m = .executorOrAdministratorForEachDecedent)))

theorem oneDecedent_agrees (day due : Date) (e : EstateHistory) (m : Maker) :
    oneDecedent day due e = m ↔ oneDecedentLaw day due e m := by
  simp only [oneDecedent,oneDecedentLaw,←authority_agrees,←overriddenJoint_agrees]
  cases survivorAuthority day due e <;> cases overriddenJoint day due e <;> simp [eq_comm]

def requiredMaker (x : StatusElection) (e : EstateHistory) : Maker :=
  if !(x.proposed == .joint && statusAllowed x) then .noJoint
  else match x.taxpayer.diedByJointFiling, x.partner.diedByJointFiling with
    | true, true => .executorOrAdministratorForEachDecedent
    | false, false => .noDecedent
    | true, false => oneDecedent x.proposedDay x.partner.separateReturnDue e
    | false, true => oneDecedent x.proposedDay x.taxpayer.separateReturnDue e

def makersLaw (x : StatusElection) (e : EstateHistory) (m : Maker) : Prop :=
  let joint := permissibleStatus x ∧ x.proposed = .joint
  (¬joint ∧ m = .noJoint) ∨ (joint ∧
    ((x.taxpayer.diedByJointFiling ∧ x.partner.diedByJointFiling ∧ m = .executorOrAdministratorForEachDecedent) ∨
     (x.taxpayer.diedByJointFiling = false ∧ x.partner.diedByJointFiling = false ∧ m = .noDecedent) ∨
     (x.taxpayer.diedByJointFiling ∧ x.partner.diedByJointFiling = false ∧
       oneDecedentLaw x.proposedDay x.partner.separateReturnDue e m) ∨
     (x.taxpayer.diedByJointFiling = false ∧ x.partner.diedByJointFiling ∧
       oneDecedentLaw x.proposedDay x.taxpayer.separateReturnDue e m)))

theorem maker_agrees (x : StatusElection) (e : EstateHistory) (m : Maker) :
    requiredMaker x e = m ↔ makersLaw x e m := by
  unfold requiredMaker makersLaw
  simp only [←statusAllowed_agrees,←oneDecedent_agrees]
  cases a : x.taxpayer.diedByJointFiling <;> cases b : x.partner.diedByJointFiling <;> simp <;> grind

structure FilingFacts where
  election : StatusElection
  estateOfSoleDecedent : EstateHistory
  deriving Repr, ToJson, FromJson

structure FilingRule where
  atProposedJointOrSeparateFiling : StatusEffect
  makerAndLaterDisaffirmance : Maker
  deriving Repr, DecidableEq, ToJson

def filingMissing :=
  "Supply consistent taxable periods, filing dates, federal return status if required, and representative dates."

def filingEvidence (x : StatusElection) (e : EstateHistory) :=
  validParty x.taxpayer && x.proposedDay.valid &&
  (!couples x.relationAtCloseOrDeath || validParty x.partner) &&
  (!x.requiredFederal || partnersD x || x.actualFederalStatusSameYear.isSome) &&
  e.executorOrAdministratorAppointed.all Date.valid &&
  e.representativeMadeSeparateForSameYear.all Date.valid && e.holidays.all Date.valid &&
  (x.taxpayer.diedByJointFiling == x.partner.diedByJointFiling ||
    (lastWorkingDay (if x.taxpayer.diedByJointFiling then x.partner.separateReturnDue
      else x.taxpayer.separateReturnDue) 12 e.holidays).isSome)

def filingRun (f : FilingFacts) : Outcome FilingRule :=
  let x := f.election
  let e := f.estateOfSoleDecedent
  recordWhen (x.relationAtCloseOrDeath != .estateOrEntity)
    (filingEvidence x e) filingMissing ⟨statusEffect x,requiredMaker x e⟩

def filingLaw (f : FilingFacts) : Outcome FilingRule → Prop :=
  let x := f.election
  let e := f.estateOfSoleDecedent
  recordLaw (x.relationAtCloseOrDeath ≠ .estateOrEntity)
    (filingEvidence x e) filingMissing fun r =>
      describesStatus x r.atProposedJointOrSeparateFiling ∧ makersLaw x e r.makerAndLaterDisaffirmance

theorem filing_agrees (f : FilingFacts) (y : Outcome FilingRule) : filingRun f = y ↔ filingLaw f y := by
  apply record_agrees
  · simp
  · rfl
  · rintro ⟨a,b⟩
    simp [maker_agrees,statusEffect_agrees]

def filingStatus : Rule :=
  rule filingLaw filingRun filing_agrees ⟨splitStatus,⟨false,none,false,false,none,[]⟩⟩

def laterExecutor (day : Nat) : EstateHistory :=
  ⟨false,some ⟨2026,5,3⟩,false,true,some ⟨2027,4,day⟩,[]⟩

theorem executor_window :
    oneDecedent ⟨2026,4,14⟩ ⟨2026,4,15⟩ (laterExecutor 15) = .survivorReturnDeemedSeparate ∧
    oneDecedent ⟨2026,4,14⟩ ⟨2026,4,15⟩ (laterExecutor 16) = .survivorMaySignForBoth ⟨2027,4,15⟩ ∧
    oneDecedent ⟨2026,4,1⟩ ⟨2026,4,15⟩
      {laterExecutor 15 with
        executorOrAdministratorAppointed := some ⟨2026,4,10⟩
        representativeMadeSeparateForSameYear := none} =
      .executorOrAdministratorForEachDecedent := by decide +kernel

def earlyDeceased : ReturnParty :=
  {calendarParty with periodEnd := ⟨2025,10,20⟩,diedByJointFiling := true,yearEndedAtDeath := true}

theorem different_years_need_same_start_and_death :
    jointYears earlyDeceased calendarParty = true ∧
    jointYears earlyDeceased {calendarParty with survivorRepartneredBeforeYearEnd := true} = false ∧
    jointYears earlyDeceased {calendarParty with fractionalYearUnder443a := true} = false ∧
    jointYears earlyDeceased {calendarParty with periodStart := ⟨2025,2,1⟩} = false := by decide +kernel


def executorBeforeDue : EstateHistory :=
  ⟨false,some ⟨2026,4,10⟩,false,true,some ⟨2026,4,13⟩,[]⟩

theorem early_joint_and_later_separate :
    survivorAuthority ⟨2026,4,1⟩ ⟨2026,4,15⟩ executorBeforeDue = false ∧
    oneDecedent ⟨2026,4,1⟩ ⟨2026,4,15⟩ executorBeforeDue = .survivorReturnDeemedSeparate ∧
    oneDecedent ⟨2026,4,11⟩ ⟨2026,4,15⟩ executorBeforeDue = .executorOrAdministratorForEachDecedent := by
  decide +kernel

def partnerHousehold : StatusElection :=
  { splitStatus with
    relationAtCloseOrDeath := .registeredPartners
    registeredAtCloseButFederalJointProhibited := true
    actualFederalStatusSameYear := some .headOfHousehold
    proposed := .headOfHousehold
    headOfHouseholdUnderSeparateSpouseTests := true
    priorStateJointForSameYear := false }

theorem household_depends_on_federal_and_state_tests :
    statusAllowed partnerHousehold = true ∧
    statusAllowed {partnerHousehold with actualFederalStatusSameYear := some .single} = false ∧
    statusAllowed {partnerHousehold with headOfHouseholdUnderSeparateSpouseTests := false} = false := by
  decide +kernel

end TaxLaw.CheckCalifornia
