import TaxLaw.CheckCaliforniaFilingStatus

namespace TaxLaw.CheckCalifornia
open Lean StatutoryCheck California

structure FederalSwitch where
  unextendedLastDay : Date
  lastFilingDayIncludingExtensions : Date
  jointFiledOn : Date
  earlierSeparateFiled : Bool
  jointOriginallyAmongEligible6013aStatuses : Bool
  anyRequiredDecedentRepresentativeSigned : Bool
  eitherMailedDeficiencyWithTimelyTaxCourtPetition : Bool
  eitherBeganSameYearRecoverySuit : Bool
  eitherEnteredClosingAgreementOrCompromise : Bool
  holidays : List Date
  deriving Repr, ToJson, FromJson

def federalLimit (f : FederalSwitch) := lastWorkingDay f.unextendedLastDay 36 f.holidays

def changedFederal (day : Date) (f : FederalSwitch) : Bool :=
  f.earlierSeparateFiled && f.jointOriginallyAmongEligible6013aStatuses &&
  f.anyRequiredDecedentRepresentativeSigned &&
  !(f.eitherMailedDeficiencyWithTimelyTaxCourtPetition || f.eitherBeganSameYearRecoverySuit ||
    f.eitherEnteredClosingAgreementOrCompromise) &&
  f.lastFilingDayIncludingExtensions.stamp < f.jointFiledOn.stamp &&
  f.jointFiledOn.stamp ≤ day.stamp &&
  (federalLimit f).any (fun d => f.jointFiledOn.stamp ≤ d.stamp)

def change6013b (day : Date) (f : FederalSwitch) : Prop :=
  f.jointOriginallyAmongEligible6013aStatuses ∧ f.earlierSeparateFiled ∧
  f.lastFilingDayIncludingExtensions.stamp < f.jointFiledOn.stamp ∧
  (∃ d, federalLimit f = some d ∧ f.jointFiledOn.stamp ≤ d.stamp) ∧
  f.anyRequiredDecedentRepresentativeSigned ∧ f.jointFiledOn.stamp ≤ day.stamp ∧
  f.eitherMailedDeficiencyWithTimelyTaxCourtPetition = false ∧
  f.eitherBeganSameYearRecoverySuit = false ∧ f.eitherEnteredClosingAgreementOrCompromise = false

theorem changedFederal_agrees (day : Date) (f : FederalSwitch) :
    changedFederal day f = true ↔ change6013b day f := by
  cases h : federalLimit f <;> simp [changedFederal,change6013b,h]; grind

structure PriorReturn where
  filed : Date
  payments : Nat
  credits : Nat
  refunds : Nat
  otherRepayments : Nat
  deriving Repr, ToJson, FromJson

def netPrior (a : Option PriorReturn) : Int :=
  match a with
  | none => 0
  | some r => Int.ofNat (r.payments + r.credits) - (r.refunds + r.otherRepayments)

structure JointSwitch where
  statusAfterFederalChange : StatusElection
  unextendedStateLastDay : Date
  stateFilingPeriodLastDay : Date
  firstSeparate : Option PriorReturn
  secondSeparate : Option PriorReturn
  amendedFederal : Option FederalSwitch
  eitherMailed19033WithProtest19041 : Bool
  eitherMailed19033WithAppeal19045 : Bool
  eitherBeganSameYearRecoverySuit : Bool
  eitherEntered19441 : Bool
  representativeFiledForFirst : Bool
  representativeFiledForSecond : Bool
  actuallyMadeJoint : Bool
  holidays : List Date
  deriving Repr, ToJson, FromJson

def stateLimit (x : JointSwitch) := lastWorkingDay x.unextendedStateLastDay 48 x.holidays

def stateBar (x : JointSwitch) : Bool :=
  x.eitherMailed19033WithProtest19041 || x.eitherMailed19033WithAppeal19045 ||
  x.eitherBeganSameYearRecoverySuit || x.eitherEntered19441 ||
    (stateLimit x).any (fun d => d.stamp < x.statusAfterFederalChange.proposedDay.stamp)

def forbidden18526 (x : JointSwitch) : Prop :=
  (∃ d, stateLimit x = some d ∧ d.stamp < x.statusAfterFederalChange.proposedDay.stamp) ∨
  x.eitherMailed19033WithProtest19041 ∨ x.eitherMailed19033WithAppeal19045 ∨
  x.eitherBeganSameYearRecoverySuit ∨ x.eitherEntered19441

theorem stateBar_agrees (x : JointSwitch) :
    stateBar x = true ↔ forbidden18526 x := by
  cases h : stateLimit x <;> simp [stateBar,forbidden18526,h] <;> grind

def mayAmend (x : JointSwitch) : Bool :=
  let e := x.statusAfterFederalChange
  (x.firstSeparate.isSome || x.secondSeparate.isSome) &&
    x.stateFilingPeriodLastDay.stamp < e.proposedDay.stamp && e.proposed == .joint &&
    !partnersD e && statusAllowed e && !stateBar x &&
    x.amendedFederal.any (changedFederal e.proposedDay)

def possible18522 (x : JointSwitch) : Prop :=
  let e := x.statusAfterFederalChange
  e.proposed = .joint ∧ permissibleStatus e ∧ partnersD e = false ∧
  (∃ f, x.amendedFederal = some f ∧ change6013b e.proposedDay f) ∧
  (x.firstSeparate.isSome ∨ x.secondSeparate.isSome) ∧
  x.stateFilingPeriodLastDay.stamp < e.proposedDay.stamp ∧ ¬forbidden18526 x

theorem mayAmend_agrees (x : JointSwitch) :
    mayAmend x = true ↔ possible18522 x := by
  cases h : x.amendedFederal <;>
    simp [mayAmend,possible18522,h,←changedFederal_agrees,←statusAllowed_agrees,←stateBar_agrees]; grind

def replaced (x : JointSwitch) : Bool :=
  mayAmend x && x.actuallyMadeJoint &&
    (!x.statusAfterFederalChange.taxpayer.diedByJointFiling || x.representativeFiledForFirst) &&
    (!x.statusAfterFederalChange.partner.diedByJointFiling || x.representativeFiledForSecond)

def made18522 (x : JointSwitch) : Prop :=
  x.actuallyMadeJoint ∧ possible18522 x ∧
  (x.statusAfterFederalChange.taxpayer.diedByJointFiling → x.representativeFiledForFirst) ∧
  (x.statusAfterFederalChange.partner.diedByJointFiling → x.representativeFiledForSecond)

theorem replaced_agrees (x : JointSwitch) : replaced x = true ↔ made18522 x := by
  simp [replaced,made18522,←mayAmend_agrees]; grind

def grossPriorPayments (x : Option PriorReturn) : Nat :=
  (x.map (fun r => r.payments+r.credits)).getD 0
def grossPriorRepayments (x : Option PriorReturn) : Nat :=
  (x.map (fun r => r.refunds+r.otherRepayments)).getD 0

theorem balances (a b : Option PriorReturn) (n : Int) :
    netPrior a + netPrior b = n ↔
    n + grossPriorRepayments a + grossPriorRepayments b =
      Int.ofNat (grossPriorPayments a + grossPriorPayments b) := by
  cases a <;> cases b <;> simp [netPrior,grossPriorRepayments,grossPriorPayments] <;> omega

structure SwitchEffect where
  barredBy18526 : Bool
  mayElect18522WithProperMakers : Bool
  needExecutorOrAdministratorForFirst : Bool
  needExecutorOrAdministratorForSecond : Bool
  jointConstitutesBothReturns : Bool
  priorNetCentsPaidTowardJoint : Option Int
  deriving Repr, DecidableEq, ToJson

def switchEffect (x : JointSwitch) : SwitchEffect :=
  let can := mayAmend x
  let made := replaced x
  ⟨stateBar x,can,can && x.statusAfterFederalChange.taxpayer.diedByJointFiling,
    can && x.statusAfterFederalChange.partner.diedByJointFiling,made,
    if made then some (netPrior x.firstSeparate + netPrior x.secondSeparate) else none⟩

def describesSwitch (x : JointSwitch) (r : SwitchEffect) : Prop :=
  (r.barredBy18526 = true ↔ forbidden18526 x) ∧
  (r.mayElect18522WithProperMakers = true ↔ possible18522 x) ∧
  (r.needExecutorOrAdministratorForFirst = true ↔ possible18522 x ∧ x.statusAfterFederalChange.taxpayer.diedByJointFiling) ∧
  (r.needExecutorOrAdministratorForSecond = true ↔ possible18522 x ∧ x.statusAfterFederalChange.partner.diedByJointFiling) ∧
  (r.jointConstitutesBothReturns = true ↔ made18522 x) ∧
  (∀ n, r.priorNetCentsPaidTowardJoint = some n ↔ made18522 x ∧
    n + grossPriorRepayments x.firstSeparate + grossPriorRepayments x.secondSeparate =
      Int.ofNat (grossPriorPayments x.firstSeparate + grossPriorPayments x.secondSeparate))

theorem switchEffect_agrees (x : JointSwitch) (r : SwitchEffect) :
    switchEffect x = r ↔ describesSwitch x r := by
  rcases r with ⟨a,b,c,d,e,f⟩
  unfold switchEffect describesSwitch
  rw [SwitchEffect.mk.injEq,bool_equivalence _ a,bool_equivalence _ b,
    bool_equivalence _ c,bool_equivalence _ d,bool_equivalence _ e,option_iff_some _ f]
  simp only [←stateBar_agrees,←mayAmend_agrees,←replaced_agrees,←balances]
  cases replaced x <;> simp

def amendmentEvidence (x : JointSwitch) : Bool :=
  let e := x.statusAfterFederalChange
  let separateOK := fun r : PriorReturn => r.filed.valid && r.filed.stamp ≤ e.proposedDay.stamp
  validParty e.taxpayer && validParty e.partner && e.proposedDay.valid &&
  x.unextendedStateLastDay.valid && x.stateFilingPeriodLastDay.valid &&
  x.unextendedStateLastDay.stamp ≤ x.stateFilingPeriodLastDay.stamp &&
  x.holidays.all Date.valid && (stateLimit x).isSome &&
  x.firstSeparate.all separateOK && x.secondSeparate.all separateOK &&
  x.amendedFederal.all fun f => f.jointFiledOn.valid && f.unextendedLastDay.valid &&
    f.lastFilingDayIncludingExtensions.valid && f.unextendedLastDay.stamp ≤ f.lastFilingDayIncludingExtensions.stamp &&
    f.holidays.all Date.valid && (federalLimit f).isSome && e.actualFederalStatusSameYear == some .joint

def amendmentMissing :=
  "Verify separate filings, the two calendars and the same-year federal joint amendment."

def switchRun (x : JointSwitch) : Outcome SwitchEffect :=
  recordWhen (couples x.statusAfterFederalChange.relationAtCloseOrDeath)
    (amendmentEvidence x) amendmentMissing (switchEffect x)

def switchLaw (x : JointSwitch) : Outcome SwitchEffect → Prop :=
  recordLaw (x.statusAfterFederalChange.relationAtCloseOrDeath = .registeredPartners ∨
    x.statusAfterFederalChange.relationAtCloseOrDeath = .married)
    (amendmentEvidence x) amendmentMissing (describesSwitch x)

theorem switch_agrees (x : JointSwitch) (y : Outcome SwitchEffect) :
    switchRun x = y ↔ switchLaw x y := by
  apply record_agrees
  · simp [couples,or_comm]
  · rfl
  · exact switchEffect_agrees x

def sampleAmendment : JointSwitch :=
  let due := Date.mk 2026 4 15
  let e := {splitStatus with proposed := .joint,proposedDay := ⟨2030,4,15⟩,priorStateJointForSameYear := false}
  ⟨e,due,due,some ⟨due,9000,500,800,0⟩,some ⟨due,0,0,0,30⟩,
    some ⟨due,due,⟨2029,3,1⟩,true,true,true,false,false,false,[]⟩,
    false,false,false,false,false,false,true,[]⟩

def jointAmendment : Rule := rule switchLaw switchRun switch_agrees sampleAmendment

theorem longer_state_period_preserves_federal_requirement :
    switchRun sampleAmendment = .ordinary ⟨false,true,false,false,true,some 8670⟩ ∧
    mayAmend {sampleAmendment with amendedFederal := none} = false ∧
    mayAmend {sampleAmendment with eitherMailed19033WithAppeal19045 := true} = false ∧
    mayAmend {sampleAmendment with amendedFederal :=
      sampleAmendment.amendedFederal.map fun f => {f with jointFiledOn := ⟨2030,3,1⟩}} = false := by decide +kernel

def afterDeathAmendment : JointSwitch :=
  {sampleAmendment with statusAfterFederalChange :=
    {sampleAmendment.statusAfterFederalChange with partner := earlyDeceased}}

theorem changed_return_needs_executor_even_when_survivor_could_sign_original :
    mayAmend afterDeathAmendment = true ∧ replaced afterDeathAmendment = false ∧
    replaced {afterDeathAmendment with representativeFiledForSecond := true} = true := by decide +kernel

end TaxLaw.CheckCalifornia
