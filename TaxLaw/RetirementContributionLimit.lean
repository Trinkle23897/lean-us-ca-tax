import TaxLaw.RetirementReportCopies
import TaxLaw.IRAandStudent
namespace TaxLaw.RetirementLaw
open Lean
open TaxCode.Individual (Filing)

/-- The sector and reason are tested per participation. A volunteer
    or reservist covered by another plan can still be active through
    that other plan. Vesting is immaterial to this test. -/
inductive CoveragePlan where
  | qualified401aAnd501 | annuity403a | sheltered403b | sep | simple | c18Deductible
  | publicPlan | eligible457b
  | publicAsVolunteerFirefighter (openingAnnualAnnuity65 : Nat)
  | publicAsReservist (activeDaysNotForTraining : Nat)
  | other
  deriving Repr, DecidableEq, ToJson, FromJson

def counts219 : CoveragePlan → Bool
  | .publicAsReservist days => days > 90
  | .publicAsVolunteerFirefighter benefit => benefit > 1800
  | .eligible457b | .other => false
  | _ => true

def coverageException : CoveragePlan → Prop
  | .publicAsReservist days => days ≤ 90
  | .publicAsVolunteerFirefighter amount => amount ≤ 1800
  | .eligible457b | .other => True
  | _ => False

def active (forPlanYearEndingInTaxYear : List CoveragePlan) := forPlanYearEndingInTaxYear.any counts219

theorem exceptions_per_plan (l : List CoveragePlan) (v : Bool) :
    some (active l) = some v ↔ (v ↔ ∃ k ∈ l, ¬coverageException k) := by
  have h (k : CoveragePlan) : counts219 k ↔ ¬coverageException k := by
    cases k <;> simp [counts219,coverageException]
  have both : active l ↔ ∃ k ∈ l, ¬coverageException k := by simp [active,h]
  cases v <;> grind

inductive SourceOfCash where
  | wages | taxableEarned401c2 | differential3401h2 | taxableGraduateOrPostdocAid
  | excludedCombat112 | taxableReceivedUnderFormer71 | pensionOrAnnuity | deferredCompensation | otherNoncompensation
  deriving Repr, DecidableEq, ToJson, FromJson

/-- Only the earned/includible amounts and the §112 amount
    specified here. Taxable legacy alimony requires the old §219(f)
    rule under the effective-date provisions of P.L. 115-97. -/
def countedForLimit (k : SourceOfCash) :=
  ![SourceOfCash.pensionOrAnnuity,.deferredCompensation,.otherNoncompensation].contains k

def compensation219 (x : List (SourceOfCash × Nat)) :=
  ((x.filter (fun p => countedForLimit p.1)).map Prod.snd).sum

theorem no_pension_compensation (x : List (SourceOfCash × Nat)) (v : Nat) :
    some (compensation219 x) = some v ↔
      v + ((x.filter (fun p => !countedForLimit p.1)).map Prod.snd).sum = (x.map Prod.snd).sum := by
  have e : compensation219 x + ((x.filter (fun p => !countedForLimit p.1)).map Prod.snd).sum =
      (x.map Prod.snd).sum := by
    induction x with
    | nil => rfl
    | cons p xs ih =>
      cases c:countedForLimit p.1 <;> simp [compensation219,c] at * <;> omega
  simp only [Option.some.injEq]
  omega

inductive LimitClause where
  | ira219 | coverage162l | retirement404 | other
  deriving Repr, DecidableEq, ToJson, FromJson

def stateCompensation (z : LimitClause × Bool × Nat) : Option Nat :=
  if z.1 == .ira219 || (z.2.1 && z.1 != .other) then some z.2.2 else none

theorem limit_by_federal_amount (q : LimitClause × Bool × Nat) (v : Option Nat) :
    some (stateCompensation q) = some v ↔
    let binds := q.1 = .ira219 ∨ (q.1 ∈ [LimitClause.coverage162l,.retirement404] ∧ q.2.1)
    (binds ∧ v = some q.2.2) ∨ (¬binds ∧ v = none) := by
  obtain ⟨k,b,n⟩ := q
  cases k <;> cases b <;> simp [stateCompensation] <;> grind

deriving instance ToJson, FromJson, Repr for Adjustment.Person
deriving instance FromJson for Adjustment.Limit

def regularIRA (x : Adjustment.Person) :=
  if Adjustment.admissible x then some (Adjustment.ira x) else none

def Limit219 (x : Adjustment.Person) (v : Adjustment.Limit) :=
  Adjustment.timely x.contribution x.deadlineWithoutExtensions ∧
  v.atBothIRAs = min (if x.age ≥ 50 then 8000 else 7000) (Adjustment.compensationLimit x) ∧
  Adjustment.paid x.contribution ≤ v.atBothIRAs ∧
  v.afterWorkPlanTest = min (Adjustment.phase x) v.atBothIRAs ∧
  v.deductible+v.toBasis = x.contribution.traditional ∧
  v.toBasis = max x.contribution.nondeductibleDesignated (x.contribution.traditional-v.afterWorkPlanTest)

theorem phase_limit_by_owner (x : Adjustment.Person) (v : Adjustment.Limit) :
    regularIRA x = some v ↔ Limit219 x v := by
  have amt : Adjustment.maximum x =
      min (if x.age ≥ 50 then 8000 else 7000) (Adjustment.compensationLimit x) := by
    simp [Adjustment.maximum,TaxCode.Individual.A.iraDollarLimit]; split <;> simp_all
  have d : Adjustment.timely x.contribution x.deadlineWithoutExtensions →
     x.contribution.nondeductibleDesignated ≤ x.contribution.traditional := by
    simp [Adjustment.timely]
  cases v
  simp only [regularIRA,Limit219,←amt,Adjustment.admissible,Adjustment.ira]
  grind

def nearIRA (covered : Bool) : Adjustment.Person :=
  ⟨Adjustment.deposit covered,false,42,88999,0,0,.single,false,88999,Adjustment.normalDeadline⟩
end TaxLaw.RetirementLaw
