import TaxLaw.IncomeSitus

/-! §§17954 and 25141. The sports-team rule applies to its operating
    business income, not an athlete's salary. "Person" for the employee
    count means individual or corporation. All entities, including
    combinations, can be operators. Amounts taxed elsewhere and the
    reciprocal method must be separately established. -/
namespace TaxLaw.Team
open SourceReading Lean

structure Club where
  concurrentCompensatedParticipantsPublicContests : Nat
  teamEntitiesInLeague : Nat
  caAndInterstateOrInternationalLeague : Bool
  aggregatePaidAttendance : Nat
  annualGrossIncomeDollars : Nat
  leagueTerritorialRightsInCalifornia : Bool
  deriving Repr, ToJson, FromJson

def professional (c : Club) :=
  5 ≤ c.concurrentCompensatedParticipantsPublicContests && 5 ≤ c.teamEntitiesInLeague &&
  c.caAndInterstateOrInternationalLeague && 40000 ≤ c.aggregatePaidAttendance &&
  100000 ≤ c.annualGrossIncomeDollars

structure Taxed where
  compulsoryAllocationElsewhere : Bool
  paidIncomeOrFranchiseTaxOnIt : Bool
  allocatedAndTaxed : Int
  deriving Repr, ToJson, FromJson

def covered (t : Taxed) := t.compulsoryAllocationElsewhere && t.paidIncomeOrFranchiseTaxOnIt

-- A "reciprocal" entry refers to a CA-based team in the *same*
-- league, taxed by the jurisdiction where this visiting team is based.
structure Case where
  operator : Club
  activityIncome : Int
  ownOtherStates : List Taxed
  sameLeagueReciprocity : Option Taxed
  imposedMethodResult : Option Int
  entityPaidMinimumTax : Bool
  corporateOwnerOtherwiseDoesBusinessHere : Bool
  deriving Repr, ToJson, FromJson

def relief (x : Case) := ((x.ownOtherStates.filter covered).map (·.allocatedAndTaxed)).sum

inductive Factors where
  | allThreeHere | allThreeElsewhere | otherJurisdictionMethod
  deriving Repr, DecidableEq, ToJson

structure Allocation where
  propertyPayrollAndSales : Factors
  here : Option Int
  treatedAsCorporationForMinimum : Bool
  ownerMinimumSatisfied : Bool
  deriving Repr, ToJson, DecidableEq

def ordinary (x : Case) : Allocation :=
  let here := x.operator.leagueTerritorialRightsInCalifornia
  ⟨if here then .allThreeHere else .allThreeElsewhere, some (if here then x.activityIncome-relief x else 0),
   true,x.entityPaidMinimumTax && !x.corporateOwnerOtherwiseDoesBusinessHere⟩

def reciprocal (x : Case) :=
  !x.operator.leagueTerritorialRightsInCalifornia && x.sameLeagueReciprocity.any covered

def alternative (x : Case) : Allocation :=
  -- §25141(d)(2) states this section does not apply. No finding
  -- under (e) for the out-of-state reciprocal case.
  ⟨.otherJurisdictionMethod,x.imposedMethodResult,false,false⟩

def team (x : Case) := if reciprocal x then alternative x else ordinary x

theorem home_team (x : Case) (home : x.operator.leagueTerritorialRightsInCalifornia) :
    (team x).here = some (x.activityIncome - relief x) ∧
    ((team x).ownerMinimumSatisfied ↔ x.entityPaidMinimumTax ∧ x.corporateOwnerOtherwiseDoesBusinessHere = false) := by
  simp [team,ordinary,reciprocal,home]

theorem no_method_default (x : Case) (other : reciprocal x) (unknown : x.imposedMethodResult = none) :
    (team x).here = none := by simp [team,other,alternative,unknown]

def athletic : Article "CA:25141" :=
  ⟨checked (fun s => professional s.operator) reciprocal ordinary alternative team (fun _ _ => rfl)⟩

structure Mixed where
  nonresidentComputation17041i1 : Bool
  sourcesWithinAndWithout : Bool
  professionalOperations : Option Case

inductive Method where
  | ftbAllocationAndApportionment | athletic (result : Allocation)

def appliesProfessional (m : Mixed) := m.professionalOperations.any (fun c => professional c.operator)
def operations (m : Mixed) :=
  (m.professionalOperations.map fun c => Method.athletic (team c)).getD .ftbAllocationAndApportionment

def select (m : Mixed) := if appliesProfessional m then operations m else .ftbAllocationAndApportionment

theorem mixed_rule (m : Mixed) (c : Case) (supplied : m.professionalOperations = some c) :
    (professional c.operator → select m = .athletic (team c)) ∧
    (professional c.operator = false → select m = .ftbAllocationAndApportionment) := by
  unfold select appliesProfessional operations; simp [supplied]

def mixed : Article "CA:17954" :=
  ⟨checked (fun s => s.nonresidentComputation17041i1 && s.sourcesWithinAndWithout) appliesProfessional
    (fun _ => .ftbAllocationAndApportionment) operations select (fun _ _ => rfl)⟩

end TaxLaw.Team
