import TaxLaw.FilingDuty
import TaxLaw.Procedure

namespace TaxLaw.Returns
open SourceReading California Lean

structure Couple where
  spousesAtMeasurement : Bool
  rdpAtMeasurement : Bool
  decreeEndingOrSeparating : Bool
  sameBegin : Bool
  differentEnds : Bool
  differentDueToDeath : Bool
  survivorRepartneredBeforeClose : Bool
  shortYear443a1 : Bool
  other443a : Bool
  nraEitherAfterElections : Bool

def jointOK (stateOnly : Bool) (x : Couple) :=
  (x.spousesAtMeasurement || (stateOnly && x.rdpAtMeasurement)) && !x.decreeEndingOrSeparating &&
  (stateOnly || !x.nraEitherAfterElections) && x.sameBegin &&
  (!x.differentEnds || (x.differentDueToDeath && !x.survivorRepartneredBeforeClose &&
    !x.shortYear443a1 && !(stateOnly && x.other443a)))

structure Survivor where
  bothDied : Bool
  decedentAlreadyFiled : Bool
  executorAppointedByLastDayOrAlready : Bool
  executorAppointedAfterJointReturn : Bool
  separateByExecutorWithinOneYearFromLastDay : Bool

inductive Surviving where
  | executorOnly | mayFileJoint | disaffirmedBothSeparate

def representative (x : Survivor) :=
  if x.bothDied || x.decedentAlreadyFiled || x.executorAppointedByLastDayOrAlready then
    Surviving.executorOnly
  else if x.executorAppointedAfterJointReturn && x.separateByExecutorWithinOneYearFromLastDay then
    .disaffirmedBothSeparate else .mayFileJoint

structure SameStatus where
  parties : Couple
  statusAvailableUnderFederalRules : Bool
  requiredFederal : Bool
  federalUsedJoint : Bool
  usedSameStatus : Bool
  stateProposedJoint : Bool
  stateProposedSeparate : Bool
  eitherNonresidentSomePart : Bool
  activeArmedForcesOrAuxiliary : Bool
  fullNonresidentNoCAIncome : Bool
  registeredAtYearEndFederalJointBarred : Bool
  jointAlreadyAfterSeparateDeadline : Bool
  erroneousFederalStatus : Bool

def separateException (x : SameStatus) :=
  x.activeArmedForcesOrAuxiliary || x.fullNonresidentNoCAIncome

def matchStatus (x : SameStatus) :=
  if x.registeredAtYearEndFederalJointBarred then x.stateProposedJoint || x.stateProposedSeparate
  else if x.stateProposedSeparate && separateException x then true
  else if !x.requiredFederal then x.statusAvailableUnderFederalRules
  else x.usedSameStatus && x.federalUsedJoint == x.stateProposedJoint

def caAllowed (x : SameStatus) :=
  matchStatus x && !(x.stateProposedJoint && x.stateProposedSeparate) &&
  (!x.stateProposedJoint || jointOK true x.parties) &&
  (!x.jointAlreadyAfterSeparateDeadline || x.stateProposedJoint || separateException x)

inductive StatusRequest where
  | maker (x : Survivor)
  | choice (x : SameStatus)
inductive StatusAnswer where
  | maker (a : Surviving)
  | choice (allowed needsJointNR ftbMayRevise : Bool)

def prescribe : StatusRequest → StatusAnswer
  | .maker x => .maker (representative x)
  | .choice x => .choice (caAllowed x)
      (caAllowed x && x.stateProposedJoint && x.eitherNonresidentSomePart) x.erroneousFederalStatus

def statusRule : Article "CA:18521" := ⟨direct (fun _ => true) prescribe⟩

theorem cannot_split_late (x : SameStatus) (late : x.jointAlreadyAfterSeparateDeadline)
    (separate : x.stateProposedJoint = false) (normal : separateException x = false) :
    caAllowed x = false := by simp [caAllowed,late,separate,normal]

inductive NRAElection where
  | none
  | g (bothElected citizenOrResidentMarriedToNRAAtElectionClose
       everTerminatedForThisPair suspendedNeitherCitizenNorResidentAllYear : Bool)
  | h (nraAtStartResidentAtClose spouseCitizenOrResidentAtClose
       bothProperlyElected priorHThisPair : Bool)

-- The effect extends to Chapter 1 and Chapter 24 wage withholding.
def fullResident : NRAElection → Bool
  | .none => false
  | .g both mixed ended paused => both && mixed && !ended && !paused
  | .h mixed spouse both used => mixed && spouse && both && !used

structure Change where
  originalDue : Date
  requested : Date
  separateFiledAndJointWasPermissible : Bool
  filingPeriodExpired : Bool
  deficiencyNotice : Bool
  timelyTaxCourtPetitionOrCAProtestOrAppeal : Bool
  recoverySuitStarted : Bool
  closingAgreement : Bool
  usCompromise7122 : Bool
  deceased : Bool
  executorOrAdministratorSigned : Bool
  deriving Repr, ToJson, FromJson

def bar (ca : Bool) (x : Change) :=
  decide ((Procedure.months x.originalDue (if ca then 48 else 36)).stamp < x.requested.stamp) ||
  (x.deficiencyNotice && x.timelyTaxCourtPetitionOrCAProtestOrAppeal) ||
  x.recoverySuitStarted || x.closingAgreement || (!ca && x.usCompromise7122)

def converted (ca usJointB : Bool) (x : Change) :=
  x.separateFiledAndJointWasPermissible && x.filingPeriodExpired && !bar ca x &&
  (!x.deceased || x.executorOrAdministratorSigned) && (!ca || usJointB)

def changeBar : Article "CA:18526" := ⟨direct Change.separateFiledAndJointWasPermissible (bar true)⟩
def signedByExecutor : Article "CA:18524" := ⟨direct (fun x : Change => x.deceased)
  Change.executorOrAdministratorSigned⟩

-- Payment credits are reduced by money already returned to either spouse.
structure FilingChange where
  x : Change
  federalJointMade6013b : Bool
  paymentsAndCredits : Nat
  refundsAndRepayments : Nat
  otherwiseIrrevocableIncomeCreditDeductionElection : Bool

def carryPayment (v : FilingChange) : Int := (v.paymentsAndCredits : Int) - v.refundsAndRepayments
def stateConverted (v : FilingChange) := converted true v.federalJointMade6013b v.x

def concurrent : Article "CA:18522" := ⟨direct stateConverted carryPayment⟩
def fixedChoice : Article "CA:18523" := ⟨direct stateConverted
  FilingChange.otherwiseIrrevocableIncomeCreditDeductionElection⟩
def penalSeparate : Article "CA:18531" := ⟨direct stateConverted
  (fun _ => "Earlier separate filings remain returns under Chapter 9")⟩

theorem requires_actual_us (x : Change) : converted true false x = false := by simp [converted]
theorem disputed_notice (ca made : Bool) (x : Change) (mail : x.deficiencyNotice)
    (petition : x.timelyTaxCourtPetitionOrCAProtestOrAppeal) : converted ca made x = false := by
  simp [converted,bar,mail,petition]

structure Dated where
  originalDue : Date
  actualJoint : Date
  bothSeparate : Bool
  latestSeparate : Date
  latestTimelySeparate : Option Date
  otherAGI : Int
  otherGross : Nat
  exemption151PlusEligibleAgeAmount : Nat

def assessmentFiling (ca : Bool) (s : Dated) :=
  let low := if ca then (s.otherAGI ≤ 8000 && s.otherGross ≤ 10000)
             else decide (s.otherGross < s.exemption151PlusEligibleAgeAmount)
  if s.bothSeparate || low then max s.originalDue.stamp s.latestSeparate.stamp else s.actualJoint.stamp

def refund18528 (s : Dated) :=
  max s.originalDue.stamp (s.latestTimelySeparate.getD s.originalDue).stamp
def commonRefundDate (s : Dated) : Option Nat :=
  if refund18528 s == s.originalDue.stamp then some s.originalDue.stamp else none

theorem refund_review (s : Dated) :
    commonRefundDate s = none ↔ s.originalDue.stamp < (s.latestTimelySeparate.getD s.originalDue).stamp := by
  simp [commonRefundDate,refund18528]; omega

def includeThrough (s : Dated) := (Procedure.months s.actualJoint 12).stamp
def refundOriginal : Article "CA:18527" := ⟨direct (fun _ : Dated => true) Dated.originalDue⟩
def relationBack : Article "CA:18528" := ⟨direct (fun _ : Dated => true) fun s =>
  (assessmentFiling true s,refund18528 s,commonRefundDate s)⟩
def oneYear : Article "CA:18529" := ⟨direct (fun _ => true) includeThrough⟩

structure Excess where
  priorTotal : Nat
  joint : Nat
  negligentOrDisregard : Bool
  fraudulent : Bool

-- Numerators over 100. If distinct findings might both apply, obtain
-- a separate determination rather than choose or stack the two.
def penalty (x : Excess) : Option Nat :=
  if x.negligentOrDisregard && x.fraudulent then none
  else some ((x.joint-x.priorTotal)*(if x.fraudulent then 75 else if x.negligentOrDisregard then 20 else 0))

def negligent : Article "CA:18530" := ⟨direct (fun x => x.priorTotal < x.joint) penalty⟩
def endAt : Article "CA:18531.5" := ⟨direct (fun s : Bool × Date => s.1) Prod.snd⟩
structure Liability where
  parties : Couple
  atCloseOrEarlierDeath : Nat
  filedJoint : Bool
  ownIncome : Int
  spouseIncome : Int
def aggregate (ca : Bool) (x : Liability) :=
  (x.atCloseOrEarlierDeath,if x.filedJoint && jointOK ca x.parties then
    some (x.ownIncome + x.spouseIncome,"joint and several") else none)
def bothLiable : Article "CA:18532" := ⟨direct (fun _ => true) (aggregate true)⟩

inductive JointQuestion where
  | joint (x : Liability)
  | death (s : Survivor) (yearEndSurvivor : Date)
  | resident (e : NRAElection)
  | missing (otherwiseEntitled combatMissingPaid elected revoked vietnam : Bool)
      (yearBegan termination : Date)
  | newReturn (v : FilingChange)
  | dates (x : Dated)
  | penaltyItems (x : Excess)
inductive JointAnswer where
  | allowed (canFile : Bool) (liability : Nat × Option (Int × String))
  | maker (who : Surviving) (commonEnd : Date)
  | treatedResident (yes : Bool)
  | treatAliveExcept692 (yes : Bool)
  | change (carriedPaymentAndFixedChoice : Option (Int × Bool))
  | clocks (assessment refund through : Nat)
  | separateCountsCriminal (priorNegligenceAndFraud : Option (Nat × Bool × Bool))

def jointResult : JointQuestion → JointAnswer
  | .joint x => .allowed (jointOK false x.parties) (aggregate false x)
  | .death s d => .maker (representative s) d
  | .resident e => .treatedResident (fullResident e)
  | .missing a b c d v y t => .treatAliveExcept692
      (a && b && c && !d && (v || y.stamp ≤ (Procedure.months t 24).stamp))
  | .newReturn x => .change (if converted false false x.x then
      some (carryPayment x,x.otherwiseIrrevocableIncomeCreditDeductionElection) else none)
  | .dates s => .clocks (assessmentFiling false s) s.originalDue.stamp (includeThrough s)
  | .penaltyItems x => .separateCountsCriminal (if x.joint > x.priorTotal then
      some (x.priorTotal,x.negligentOrDisregard,x.fraudulent) else none)

def federalJoint : Article "US:6013" := ⟨direct (fun _ => true) jointResult⟩

-- Nominal dates. Neither a notice alone nor the longer state window
-- can substitute for actually making a permitted federal amendment.
structure Amend where
  federal : Change
  california : Change
  madeFederal : Bool
  verifiedCalendarNoOtherBars : Bool
  deriving Repr, ToJson, FromJson
structure Permissions where
  federalDeadline : Nat
  stateDeadline : Nat
  canMakeFederal : Bool
  stateBar18526 : Bool
  canMakeState : Bool
  deriving DecidableEq, Repr, ToJson

def amend (a : Amend) : Except String Permissions := do
  let valid := fun c : Change => c.originalDue.valid && c.requested.valid &&
    c.originalDue.year == 2026 && c.originalDue.stamp < c.requested.stamp
  if !a.verifiedCalendarNoOtherBars || !valid a.federal || !valid a.california ||
      (a.madeFederal && a.federal.requested.stamp > a.california.requested.stamp) then
    throw "Verify unextended dates for 2025 and effective filing, deadlines, tolling, prior elections and all bars"
  let us := converted false false a.federal
  return ⟨(Procedure.months a.federal.originalDue 36).stamp,(Procedure.months a.california.originalDue 48).stamp,
    us,bar true a.california,converted true (us && a.madeFederal) a.california⟩

def propose (usYear : Nat) : Amend :=
  let c : Change := ⟨⟨2026,4,15⟩,⟨usYear,3,1⟩,true,true,false,false,false,false,false,false,false⟩
  ⟨c,{c with requested := ⟨2030,3,15⟩},true,true⟩

theorem longer_window :
    (amend (propose 2029)).toOption.map (·.canMakeState) = some true ∧
    (amend (propose 2030)).toOption.map (fun r => (r.stateBar18526,r.canMakeState)) = some (false,false) := by
  decide +kernel

end TaxLaw.Returns
