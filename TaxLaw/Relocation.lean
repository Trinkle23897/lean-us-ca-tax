import TaxLaw.SourceReading
import TaxLaw.PersonalChecks

namespace TaxLaw.Relocate
open SourceReading Lean

inductive Event where
  | activeDutyPCS | authorizedSpouseOrDependentPCS
  | newWork | retireeFromAbroad | survivorReturnFromAbroadWithinSixMonths
  | other
  deriving Repr, DecidableEq, FromJson, ToJson

inductive Test where
  | employee (weeksInFirstTwelve : Nat)
  | combinedEmployment (weeksInFirstTwelve weeksInFirstTwentyFour : Nat)
  | deathOrDisability | employerTransferAfterQualifyingStart
  | involuntarySeparationOtherThanMisconductAfterQualifyingStart
  | none
  deriving Repr, FromJson, ToJson

def satisfied : Test → Bool
  | .employee n => n ≥ 39
  | .combinedEmployment m n => m ≥ 39 && n ≥ 78
  | .none => false
  | _ => true

def possible : Test → Bool
  | .employee n => n ≤ 53
  | .combinedEmployment m n => m ≤ 53 && m ≤ n && n ≤ m+53
  | _ => true

structure Move where
  event : Event
  beyondUSOrTerritories : Bool
  citizenOrResident : Bool
  distanceToFormerWork : Nat
  distanceToNewWork : Nat
  head : Test
  spouseOnJointReturn : Option Test
  electWhileStillExpectedAndPossible : Bool
  householdTransport : Nat
  qualifyingInTransitStorage : Nat
  travelExcludingMeals : Nat
  reimbursement : Nat
  eligibleToExcludeIfMoveQualifies : Nat
  deriving Repr, FromJson, ToJson

def military (x : Move) := x.event == .activeDutyPCS || x.event == .authorizedSpouseOrDependentPCS
def timePassed (x : Move) :=
  x.event != .newWork || satisfied x.head || x.spouseOnJointReturn.any satisfied
def allowed (ca : Bool) (x : Move) :=
  military x || (ca && x.event != .other && (!x.beyondUSOrTerritories || x.citizenOrResident) &&
    x.distanceToFormerWork+50 ≤ x.distanceToNewWork &&
    (timePassed x || x.electWhileStillExpectedAndPossible))
def cost (x : Move) := x.householdTransport+x.qualifyingInTransitStorage+x.travelExcludingMeals
def clean (x : Move) :=
  possible x.head && x.spouseOnJointReturn.all possible &&
  x.eligibleToExcludeIfMoveQualifies ≤ x.reimbursement

structure Result where
  allowed : Bool
  deducted : Nat
  excluded : Nat
  wages : Nat
  revisitTimeTest : Bool
  deriving Repr, ToJson, DecidableEq

def result (ca : Bool) (x : Move) : Result :=
  let ok := allowed ca x
  let v := if ok then cost x else 0
  let paid := min v (min x.reimbursement x.eligibleToExcludeIfMoveQualifies)
  ⟨ok,v-paid,paid,x.reimbursement-paid,ok && !timePassed x⟩

theorem no_double_moving (ca : Bool) (x : Move) :
    let t := result ca x
    t.deducted+t.excluded = (if allowed ca x then cost x else 0) ∧
    t.excluded+t.wages = x.reimbursement := by simp only [result]; omega

theorem short_move (x : Move) (m : military x = false)
    (s : x.distanceToNewWork < x.distanceToFormerWork+50) : allowed true x = false :=
  by simp [allowed,m,Nat.not_le.mpr s]

theorem federal_2025 (x : Move) : allowed false x = military x := by simp [allowed]

def moving : Article "US:217" := ⟨direct clean (result false)⟩

inductive Issue where
  | relocation (x : Move)
  | research174 | fringe274 | auto280F
  | recaptureFirstFailureYear (notAmended : Bool) (originallyDeducted priorBenefit : Nat)

inductive Treatment where
  | relocation (x : Result)
  | incorporateAsOf (date : Nat)
  | noTCJAAmendment (publicLawSection : Nat)
  | include (value : Nat)

def valid : Issue → Bool
  | .relocation x => clean x
  | _ => true

def modification : Issue → Treatment
  | .relocation x => .relocation (result true x)
  | .research174 => .incorporateAsOf 20150101
  | .fringe274 => .noTCJAAmendment 13304
  | .auto280F => .noTCJAAmendment 13202
  | .recaptureFirstFailureYear noChange total benefit => .include (if noChange then min total benefit else 0)

def california : Article "CA:17201.1" := ⟨direct valid modification⟩

end TaxLaw.Relocate
