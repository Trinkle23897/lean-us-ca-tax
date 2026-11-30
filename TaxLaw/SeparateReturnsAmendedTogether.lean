import TaxLaw.NonresidentElectionYears
import TaxLaw.TaxProcedureDecisions
namespace TaxLaw.CodeConstructionLaw
open Lean
open TaxLaw.ReturnsAndCollectionLaw (resolve permits Resolution casesFor resolve_by_cases prescribed_effect)
open California (Date)
open Returns (FilingChange Change Dated Excess)
deriving instance Repr, ToJson, FromJson for FilingChange, Excess

structure SwitchReturns where
  election : FilingChange
  bothFiledSeparately : Bool
  lastSeparate : Date
  lastTimelySeparate : Option Date
  separateReturnMinimumDate : Date
  nonfilerAGI : Int
  nonfilerGross : Nat
  nonfiler65OrOlder : Bool
  actuallyMadeJoint : Bool
  amountsCents : Excess
  closedAtFilingPlace : List Date
  deriving Repr, ToJson, FromJson

def anniversary (ca : Bool) (q : SwitchReturns) :=
  Procedure.months q.election.x.originalDue (if ca then 48 else 36)

def electionDeadline (ca : Bool) (q : SwitchReturns) :=
  Returns.following (anniversary ca q) q.closedAtFilingPlace

def withinSwitch (ca : Bool) (q : SwitchReturns) :=
  (electionDeadline ca q).any (fun d => q.election.x.requested.stamp ≤ d.stamp)

def recordedSwitch (q : SwitchReturns) :=
  let x := q.election.x
  x.originalDue.valid && x.requested.valid && q.lastSeparate.valid && q.separateReturnMinimumDate.valid &&
    q.closedAtFilingPlace.all Date.valid && q.lastTimelySeparate.all
      (fun d => d.valid && d.stamp ≤ q.lastSeparate.stamp) &&
    q.lastSeparate.stamp ≤ x.requested.stamp && x.originalDue.stamp < x.requested.stamp

-- Apply the date bar on the adjusted calendar. The other statutory bars
-- are identical to those in the ordinary joint-return procedure.
def canSwitch (ca : Bool) (q : SwitchReturns) :=
  let x := q.election.x
  recordedSwitch q && withinSwitch ca q &&
    Returns.converted ca q.election.federalJointMade6013b {x with requested:=anniversary ca q}

def switched (ca : Bool) (q : SwitchReturns) := q.actuallyMadeJoint && canSwitch ca q

def comparison2025 (q : SwitchReturns) : Nat :=
  if q.nonfiler65OrOlder then (TaxCode.Individual.B.additionalUnit .mfs).toNat else 0

def datedSwitch (q : SwitchReturns) : Dated :=
  ⟨q.election.x.originalDue,q.election.x.requested,q.bothFiledSeparately,q.lastSeparate,
   q.lastTimelySeparate,q.nonfilerAGI,q.nonfilerGross,comparison2025 q⟩

def assessmentDay (ca : Bool) (q : SwitchReturns) :=
  Returns.assessmentFiling ca {(datedSwitch q) with originalDue:=q.separateReturnMinimumDate}

def californiaLow (q : SwitchReturns) := q.nonfilerAGI≤8000 && q.nonfilerGross≤10000

theorem state_switch_needs_actual_federal (q : SwitchReturns) (h : switched true q) :
    q.election.federalJointMade6013b ∧ withinSwitch true q := by
  simp [switched,canSwitch,Returns.converted] at h
  grind

theorem exact_switch_bar (ca : Bool) (q : SwitchReturns) :
   let x := q.election.x
   canSwitch ca q ↔
      recordedSwitch q ∧ withinSwitch ca q ∧ x.separateFiledAndJointWasPermissible ∧
      x.filingPeriodExpired ∧ ¬(x.deficiencyNotice ∧ x.timelyTaxCourtPetitionOrCAProtestOrAppeal) ∧
      ¬x.recoverySuitStarted ∧ ¬x.closingAgreement ∧ (ca ∨ ¬x.usCompromise7122) ∧
      (¬x.deceased ∨ x.executorOrAdministratorSigned) ∧ (¬ca ∨ q.election.federalJointMade6013b) := by
  simp [canSwitch,Returns.converted,Returns.bar,anniversary,and_assoc]
  grind

theorem date_for_state_assessment (q : SwitchReturns) :
    assessmentDay true q =
      if q.bothFiledSeparately || californiaLow q then
        max q.lastSeparate.stamp q.separateReturnMinimumDate.stamp
      else q.election.x.requested.stamp := by
  change (if q.bothFiledSeparately || californiaLow q then
      max q.separateReturnMinimumDate.stamp q.lastSeparate.stamp
    else q.election.x.requested.stamp) = _
  rw [Nat.max_comm]

def barRows (ca : Bool) (q : SwitchReturns) : JointRows :=
  let x := q.election.x
  let legal := x.separateFiledAndJointWasPermissible
  let finalDay := electionDeadline ca q
  [[direction legal False "Test each bar independently."],
   [clause (legal ∧ finalDay.isSome) False
       (.designatedDate "Last election date" (finalDay.getD (anniversary ca q)).stamp),
    direction (legal ∧ finalDay.isSome ∧ ¬withinSwitch ca q) False "Election period has expired."],
   [direction (legal ∧ x.deficiencyNotice ∧ x.timelyTaxCourtPetitionOrCAProtestOrAppeal)
      False "Election barred after a mailed deficiency contested under the specified procedure."],
   [direction (legal ∧ x.recoverySuitStarted) False "Either spouse's recovery suit bars the election."],
   [direction (legal ∧ (x.closingAgreement ∨ (¬ca ∧ x.usCompromise7122)))
      False "Binding settlement bars the election."]]

def originalRows (ca : Bool) (q : SwitchReturns) : List (Norm JointEffect) :=
    [direction (canSwitch ca q) False "Spouses may replace the separate filing with a joint return.",
     direction (switched ca q) False "The joint return constitutes the return of both spouses.",
     clause (switched ca q) False (.carriedPaymentCents (Returns.carryPayment q.election))]

def irrevocable (ca : Bool) (q : SwitchReturns) :=
  direction (switched ca q ∧ q.election.otherwiseIrrevocableIncomeCreditDeductionElection)
    False "Preserve each income, deduction or credit election that would otherwise be irrevocable."

def executorSignature (q : SwitchReturns) :=
  direction (q.election.x.separateFiledAndJointWasPermissible ∧ q.election.x.deceased)
    False "Only the executor or administrator may make the amended joint return for the decedent."

def assessmentRows (ca : Bool) (q : SwitchReturns) : JointRows :=
   let active := switched ca q
   let low := if ca then californiaLow q else decide (q.nonfilerGross<comparison2025 q)
   let result := JointEffect.designatedDate "Assessment, collection and delinquency" (assessmentDay ca q)
   [[direction active False (if ca then "Deemed filing for §§19057–19067 and §19131."
                                   else "Deemed filing for §§6501 and 6651.")],
    [clause (active ∧ q.bothFiledSeparately) False result],
    [clause (active ∧ ¬q.bothFiledSeparately ∧ low) False result],
    [clause (active ∧ ¬q.bothFiledSeparately ∧ ¬low) False result]]

def refundThreshold (ca : Bool) (q : SwitchReturns) := clause (switched ca q) False
  (JointEffect.designatedDate "Refund claim deemed filing date" q.election.x.originalDue.stamp)

def includeYearAfter (ca : Bool) (q : SwitchReturns) := clause (switched ca q) False
  (JointEffect.designatedDate "Limitations include one year after actual filing, through"
    (Returns.includeThrough (datedSwitch q)))

def separateRemains (ca : Bool) (q : SwitchReturns) :=
  direction (switched ca q) False
   (if ca then "Earlier separate filing counts as a return for chapter 9."
    else "Earlier separate filing counts as a return under §§7206(1), 7206(2) and 7207.")

-- §6013(b) in source order, including the two separate functions of
-- deemed filing dates. Neither fictitious filing date moves the one-year floor.
def jointSwitchRows (q : SwitchReturns) : JointRows :=
  let a := q.amountsCents
  let more := switched false q ∧ a.priorTotal<a.joint
  [originalRows false q ++ [irrevocable false q,executorSignature q]] ++
  barRows false q ++ assessmentRows false q ++
  [[clause (switched false q ∧ ¬q.bothFiledSeparately) False
      (.exemptionPlusAdditionalAgeAmountDollars (comparison2025 q))],
   [refundThreshold false q],[includeYearAfter false q],
   [direction more False "Apply chapter 68, subchapter A, part II to the increase."],
   [clause more False (.amountShownForAccuracyPenaltyCents a.priorTotal)],
   [direction (more ∧ a.negligentOrDisregard) False "Carry negligence or disregard to the joint return."],
   [direction (more ∧ a.fraudulent) False "Carry fraud to the joint return."],
   [separateRemains false q]]

def switchedOn (day : Date) : SwitchReturns :=
  let original : Date := ⟨2026,4,15⟩
  let e : Change := ⟨original,day,true,true,false,false,false,false,false,false,false⟩
  ⟨⟨e,true,800000,95000,true⟩,false,original,some original,original,8000,10000,true,true,
    ⟨720000,740000,true,false⟩,[⟨2029,4,16⟩]⟩
end TaxLaw.CodeConstructionLaw
