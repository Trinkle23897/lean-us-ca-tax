import TaxLaw.FireReconciliation
namespace TaxLaw.Rebuilding
open Lean
open Quoted Conditional DwellingSale Home California
set_option maxRecDepth 20000

-- Federal election out and elected/revoked §121(d)(9) suspension
-- are common to both jurisdictions. Separate rules apply to
-- Peace Corps service and transitions in RTC §17152.
theorem lockouts (s : Home.Sale) (state : Bool) :
    interpret (.implication prior1031) (some true) (given s.acquiredIn1031) = implied s.acquiredIn1031 ∧
    interpret (.implication expatriate) (some true) (given s.expatriate877) = implied s.expatriate877 ∧
    (s.expatriate877 ∨ s.optedOut ∨
      (s.acquiredIn1031 ∧ s.sold.stamp < (ISO.afterMonths s.acquired 60).stamp) →
        (Home.compute s state).excluded = 0) := by
  refine ⟨consequences prior1031 (by decide) _,consequences expatriate (by decide) _,?_⟩
  intro h
  have f : Home.disallow s := by simp [Home.disallow]; grind
  simp [Home.compute,Home.limit,f]

inductive Service where
  | uniformed10_101 | foreign103_1to5
  | odni | cia | nsa | dia | nga | nro | defenseIntelligenceByReconnaissance
  | armyIntel | navyIntel | airForceIntel | marineIntel | fbiIntel
  | treasuryIntel | energyIntel | coastGuardIntel | stateINR | homelandForeignIntelAnalysis
  | peaceEmployee | peaceVolunteerOrLeader | other
  deriving Repr, DecidableEq, FromJson, ToJson

-- Identity and membership under the referenced statutes as
-- of the applicable dates are externally verified.
def service (k : Service) (employee2105 : Bool) : Duty :=
  match k with
  | .uniformed10_101 => .uniformed
  | .foreign103_1to5 => .foreignService
  | .peaceEmployee => .peaceCorpsEmployee
  | .peaceVolunteerOrLeader => .peaceCorpsVolunteer
  | .other => .other
  | _ => if employee2105 then .intelligence else .other

structure Assignment where
  agencyOrService : Service
  employee2105 : Bool
  abroad : Bool
  orderedDays : Nat
  orderIndefinite : Bool
  milesFromResidence : Nat
  requiredQuarters : Bool
  suspensionOnThisHouse : Bool
  anotherPropertyAlreadyUnderElection : Bool
  revoked : Bool
  deriving Repr, FromJson, ToJson

def orders (q : Assignment) (monthsAway : Nat) : Call :=
  ⟨service q.agencyOrService q.employee2105,q.abroad,q.orderedDays,q.orderIndefinite,
    q.milesFromResidence,q.requiredQuarters,monthsAway,q.suspensionOnThisHouse && !q.revoked,
    q.anotherPropertyAlreadyUnderElection⟩

-- Nonqualified-use exception (b)(5)(C)(ii)(II) does not
-- require a suspension election and omits Peace Corps.
def official (p : Call) :=
  extended p && match p.serviceByIndividualOrSpouse with
    | .uniformed | .foreignService | .intelligence => true
    | _ => false

theorem another_house (q : Assignment) (n : Nat) :
    let p := orders q n
    interpret (.implication oneSuspension) (some true) (given q.anotherPropertyAlreadyUnderElection) =
      implied q.anotherPropertyAlreadyUnderElection ∧
    (q.anotherPropertyAlreadyUnderElection ∨ q.revoked → months p = 60) ∧
    (eligible p → months p = 60 + min n 120) := by
  refine ⟨consequences oneSuspension (by decide) _,?_,?_⟩
  · intro h
    have f : eligible (orders q n) = false := by simp [eligible,orders]; grind
    simp [months,f]
  · intro h
    simp [months,h]
    rfl

theorem agency_requirements (k : Service) :
    (service k true = .intelligence ↔ k ≠ .uniformed10_101 ∧
      k ≠ .foreign103_1to5 ∧ k ≠ .peaceEmployee ∧ k ≠ .peaceVolunteerOrLeader ∧ k ≠ .other) ∧
      service k false ≠ .intelligence := by cases k <;> simp [service]

theorem authorized_duty (p : Call) :
    (extended p ↔ (p.indefinite ∨ p.daysOrdered > 90) ∧
                   (p.stationMiles ≥ 50 ∨ p.requiredGovernmentQuarters)) ∧
    (eligible p ↔ p.activeElection ∧ !p.electionOnOtherProperty ∧
      (official p ∨ (p.outsideUS ∧ (p.serviceByIndividualOrSpouse = .peaceCorpsVolunteer ∨
        (p.serviceByIndividualOrSpouse = .peaceCorpsEmployee ∧ extended p))))) := by
  cases h : p.serviceByIndividualOrSpouse <;> simp [eligible,official,extended,h] <;> grind

theorem actual_exemption_credit :
    California.exemption California.Examples.worker false 290000 = 57 ∧
    California.exemption California.Examples.worker false 550000 = 0 := by decide +kernel
end TaxLaw.Rebuilding
