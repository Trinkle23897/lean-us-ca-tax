import TaxLaw.EndOfEstateElection
import TaxLaw.CheckAlternatives

namespace TaxLaw.CheckRevocableEstate
open California Lean StatutoryCheck FiduciaryLaw

structure Estate where
  election : JointElection
  executorAppointedLaterWithoutUpdatedElection : Bool
  death : Date
  required706 : Bool
  finalDetermination : Option Date
  allAssetsDistributed : Option Date
  asOf : Date
  deriving Repr, FromJson, ToJson

def period (q : Estate) (j : EstateChoice) : Window :=
  ⟨q.election.ownedAtDeathByGrantorPower676Ignoring672e,j.federal,
    q.required706,q.death,q.finalDetermination,q.allAssetsDistributed,q.asOf⟩

def electionDates (q : Estate) :=
  !q.executorAppointedLaterWithoutUpdatedElection && q.asOf.valid2025 &&
  q.death.stamp ≤ q.election.firstReturnDueIncludingExtensions.stamp &&
  q.election.filed8855.all (fun day => q.death.stamp ≤ day.stamp)

structure Treatment where
  election : EstateChoice
  period : Endpoints
  deriving Repr, DecidableEq, ToJson

def choice (q : Estate) : Option Treatment := do
  let j ← mergeChoice q.election
  let w ← estateWindow (period q j)
  return ⟨j,w⟩

def Granted (q : Estate) (r : Treatment) : Prop :=
  q.election.firstReturnDueIncludingExtensions.valid ∧ q.election.filed8855.all Date.valid ∧
  (r.election.federal ↔ Together q.election) ∧ r.election.state = r.election.federal ∧
  ¬r.election.mayWithdraw ∧ ¬r.election.mayElectCaliforniaAlone ∧
  InElectionPeriod (period q r.election) r.period

theorem joint (q : Estate) (r : Treatment) : choice q = some r ↔ Granted q r := by
  rcases r with ⟨j,w⟩
  have pair : choice q = some ⟨j,w⟩ ↔
      mergeChoice q.election = some j ∧ estateWindow (period q j) = some w := by
    unfold choice
    cases h : mergeChoice q.election
    · simp
    · rename_i v
      cases g : estateWindow (period q v) <;> simp [g] <;> grind
  rw [pair,same_irrevocable_election,later_date_but_earlier_distribution]
  simp only [Granted,and_assoc]

def clarify : Outcome Treatment :=
  .needs "Check the election, any later executor appointment and the applicable closing dates."

def join (q : Estate) : Outcome Treatment :=
  if electionDates q then liftAnswer (choice q) .ordinary clarify else clarify

def Law (q : Estate) (v : Outcome Treatment) : Prop :=
  (electionDates q ∧ liftLaw (Granted q) .ordinary clarify v) ∨
  (¬electionDates q ∧ v = clarify)

theorem joins (q : Estate) (v) : join q = v ↔ Law q v := by
  simp only [join,Law,← lift_agrees (choice q) (Granted q) .ordinary clarify v (joint q)]
  grind

def estate (day : Nat) : Estate :=
  ⟨⟨true,none,true,some ⟨2024,4,14⟩,⟨2024,4,15⟩⟩,false,
    ⟨2023,5,10⟩,true,some ⟨2024,8,1⟩,none,⟨2025,5,day⟩⟩

def election := rule Law join joins (estate 9)

theorem different_endpoints :
    join (estate 9) = .ordinary ⟨⟨true,true,false,false⟩,⟨some 20250201,some 20250510,none,true⟩⟩ ∧
    join (estate 10) = .ordinary ⟨⟨true,true,false,false⟩,⟨some 20250201,some 20250510,none,false⟩⟩ :=
  by decide +kernel

structure Classification where
  separatelyTaxedTrust : Bool
  exempt501a : Bool
  nonexemptCharitable4947a1 : Bool
  deriving Repr, FromJson, ToJson

def calendar (q : Classification) : Outcome Bool :=
  if !q.separatelyTaxedTrust then .outside
  else if q.exempt501a || q.nonexemptCharitable4947a1 then .special false else .ordinary true

def CalendarRequired (q : Classification) (v : Outcome Bool) : Prop :=
  (¬q.separatelyTaxedTrust ∧ v = .outside) ∨
  (q.separatelyTaxedTrust ∧
    ((¬q.exempt501a ∧ ¬q.nonexemptCharitable4947a1 ∧ v = .ordinary true) ∨
      ((q.nonexemptCharitable4947a1 ∨ q.exempt501a) ∧ v = .special false)))

theorem taxable_year (q : Classification) (v) : calendar q = v ↔ CalendarRequired q v := by
  simp [calendar,CalendarRequired];grind

def years := rule CalendarRequired calendar taxable_year ⟨true,false,true⟩

end TaxLaw.CheckRevocableEstate
