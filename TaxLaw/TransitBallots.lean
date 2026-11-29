import TaxLaw.MunicipalConsent
namespace TaxLaw.Levy
open SourceReading Procedure Merchants Lean
structure RailCouncil where
  proceduresSupervisorsApproved : Bool
  agencyBoard : Poll
  voters : Poll
  deriving Repr, ToJson, FromJson
structure Corridor where
  peninsulaBoard : Poll
  sf : RailCouncil
  sanMateo : RailCouncil
  santaClara : RailCouncil
  operatingCapitalCaltrainAndRegionalMeasureOnly : Bool
  part16ApartFromCombinedLimitAndConstitution : Bool
  ratePPM : Nat
  deriving Repr, ToJson, FromJson
def boards (b : RailCouncil) := b.proceduresSupervisorsApproved && majority b.agencyBoard
def eligibleCaltrain (x : Corridor) :=
  superVote x.peninsulaBoard && boards x.sf && boards x.sanMateo && boards x.santaClara &&
    x.operatingCapitalCaltrainAndRegionalMeasureOnly && x.part16ApartFromCombinedLimitAndConstitution &&
    x.ratePPM > 0 && x.ratePPM ≤ 1250
def plusPoll (x y : Poll) : Poll := ⟨x.yes+y.yes,x.ofTotal+y.ofTotal⟩
def countCaltrain (x : Corridor) := plusPoll x.sf.voters (plusPoll x.sanMateo.voters x.santaClara.voters)
structure RailVote where
  submissionAuthorized : Bool
  totalYes : Nat
  totalCast : Nat
  mayExceedCap : Bool
  deriving Repr, ToJson, DecidableEq
def railVote (x : Corridor) : RailVote :=
  let v := countCaltrain x
  ⟨eligibleCaltrain x, v.yes, v.ofTotal, eligibleCaltrain x && superVote v⟩
def caltrain : Article "CA:7286.65" := ⟨onFacts railVote⟩
theorem rail_needs_local_boards (x : Corridor) (h : boards x.sf = false ∨
    boards x.sanMateo = false ∨ boards x.santaClara = false) : (railVote x).mayExceedCap = false := by
  rcases h with h | h | h <;> simp [railVote,eligibleCaltrain,h]
def train (x : Corridor) : Except String RailVote := do
  if ![x.sf,x.sanMateo,x.santaClara].all (fun y => validCount y.agencyBoard && validCount y.voters) ||
      !validCount x.peninsulaBoard then throw "Review board and voter counts."
  return railVote x
def cityRail (yes : Nat) : RailCouncil := ⟨true,⟨5,9⟩,⟨yes,100⟩⟩
def rail (sf transit : Nat) : Corridor :=
  ⟨⟨6,9⟩,{cityRail sf with agencyBoard := ⟨transit,9⟩},cityRail 60,cityRail 61,true,true,1250⟩
structure Solano where
  beniciaVallejoRatherThanFairfieldSuisun : Bool
  entireUnincorporated : Bool
def noOverlap (x y : Solano) :=
  x.beniciaVallejoRatherThanFairfieldSuisun != y.beniciaVallejoRatherThanFairfieldSuisun &&
    !(x.entireUnincorporated && y.entireUnincorporated)
def localTransit : Article "CA:7290.5" :=
  ⟨direct (fun approvalsPart16AndAreaChosenEarlierRateAndAreas : Bool × Nat × Solano × List Solano =>
    let (yes,rate,a,areas) := approvalsPart16AndAreaChosenEarlierRateAndAreas
    yes && rate > 0 && rate ≤ 10000 && areas.all (noOverlap a))
    (fun _ => "Use for approved area transportation and transit infrastructure and services, supplement only")⟩

def sdJustice : Article "CA:7286.30" :=
  ⟨onFacts (fun _ : Unit => "San Diego local justice facility inadequacy findings")⟩
def sdRate : Article "CA:7286.31" :=
  ⟨direct (fun approvedOtherIncludingLocalPPM : Bool × Nat =>
    approvedOtherIncludingLocalPPM.1 && approvedOtherIncludingLocalPPM.2+5000 ≤ 22500) (fun _ => 5000)⟩
def sdVotes : Article "CA:7286.32" :=
  ⟨asRule ⟨(fun countywideQualifiedAmendment : Poll × Bool => validCount countywideQualifiedAmendment.1),
    Prod.snd,fun x => superVote x.1,fun x => majority x.1⟩⟩
def sdSpecial : Article "CA:7286.38" := ⟨onFacts (fun p => ("Special",superVote p))⟩
def sdReduce : Article "CA:7286.33" :=
  ⟨direct (fun allowsBoardDeterminesSufficient : Bool × Bool =>
    allowsBoardDeterminesSufficient.1 && allowsBoardDeterminesSufficient.2) (fun _ => 2500)⟩
inductive Use where
  | justiceFacility | enforcementCrimePrevention | countyElection | relatedCountyLitigation | other
  deriving DecidableEq
def sdSpending : Article "CA:7286.34" := ⟨onFacts (fun atBoardDiscretion : Use => atBoardDiscretion != .other)⟩
def sdDay (action : Date) (reduce : Bool) :=
  let edge := California.Statute.plusDays 110 action
  if reduce then Local.qOnAfter edge else Local.qNext edge
def sdStarts : Article "CA:7286.35" :=
  ⟨onFacts (fun effectiveOrActionReduction : Date × Bool =>
    (sdDay effectiveOrActionReduction.1 effectiveOrActionReduction.2,"Prior administration contract"))⟩
def sdProtest : Article "CA:7286.36" :=
  ⟨direct (fun commencedCCP860 : Bool => !commencedCCP860)
    (fun _ => "Tax, bonds and related proceedings valid and uncontestable")⟩
def sdSever : Article "CA:7286.37" :=
  ⟨direct (fun otherWorksIndependently : Bool => otherWorksIndependently)
    (fun _ => "Unaffected by invalidity")⟩
theorem sd_change_window (d : Date)
    (e : California.Statute.plusDays 110 d = Local.qStart (California.Statute.plusDays 110 d)) :
    sdDay d false = Local.qNext (sdDay d true) := by
  simp only [sdDay,Local.qOnAfter,Bool.false_eq_true,↓reduceIte,beq_iff_eq,ite_eq_left e]
end TaxLaw.Levy
