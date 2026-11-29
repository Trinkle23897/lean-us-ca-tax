import TaxLaw.DistrictAssessment
import TaxLaw.AccessCredit
namespace TaxLaw.ExpenseLaw
open Lean
open Incentives (Access AccessExpense total)

def EligibleADA (c : AccessExpense) :=
  c.reasonableNecessaryADAAndStandards ∧
  (match c.kind with
   | .barrier d => d.valid ∧ d.stamp<19901106
   | .other => False
   | _ => True)

theorem barrier_date_only (c : AccessExpense) : Incentives.accepted c ↔ EligibleADA c := by
  cases h : c.kind <;> simp [Incentives.accepted,EligibleADA,h];omega

/-- One annual election and the aggregated previous-year
    tests. California §17053.42 or §23642 starts in 1996.
    Inputs include any required short-year adjustments. -/
structure AccessYear where
  taxYear : Nat
  plan : Access
  deriving Repr,ToJson,FromJson

def readyAccess (ca : Bool) (x : AccessYear) :=
 x.plan.businessTypeAggregationAndAllExpensesConfirmed && (if ca then 1996 else 1991)≤x.taxYear

def accessCredit (ca : Bool) (x : AccessYear) :=
 if readyAccess ca x then some (Incentives.earnedAccess ca x.plan) else none

def SmallAccess (ca : Bool) (q : Access) :=
  (q.previousGroupFullTimeCount≤30 ∨ q.previousNetGroupReceipts≤1000000) ∧
    (ca → q.filedHere) ∧ (¬ca → q.filedFederal)

def AccessBand (ca : Bool) (x : AccessYear) (v : Nat) :=
 let cost := total x.plan
 readyAccess ca x ∧ (¬SmallAccess ca x.plan → v=0) ∧
 (SmallAccess ca x.plan →
    (ca → v=min 125 ((cost+1)/2)) ∧
    (¬ca → v=min 5000 ((cost-250+1)/2)))

theorem ada_two_credits (ca : Bool) (x : AccessYear) (v : Nat) :
    accessCredit ca x=some v ↔ AccessBand ca x v := by
   cases ca <;> simp [accessCredit,AccessBand,SmallAccess,
      Incentives.earnedAccess, Incentives.small, Incentives.elected, Incentives.accessAmounts] <;> grind

def countFull (q : Nat × Nat) := Incentives.fullTime q.1 q.2

theorem hours_and_weeks (x : Nat × Nat) (v : Bool) :
    some (countFull x)=some v ↔ (v ↔ x.1≥30 ∧ x.2≥20) := by
  cases v <;> simp [countFull,Incentives.fullTime] <;> grind

/-- Ordinary individual or C corporation. Room is after
    minimum tax and group limits, earlier credits and any
    limitation for a disregarded entity. No assignment. -/
structure Balance where
  earned : Nat
  prior : Nat
  room : Nat
  deriving Repr,ToJson,FromJson

def drawCredit (x : Balance) :=
   let gross := x.earned+x.prior
   (min gross x.room,gross-x.room)

theorem carry_to_exhaustion (x : Balance) (v : Nat × Nat) :
  some (drawCredit x)=some v ↔
   v.1≤x.room ∧ v.1+v.2=x.earned+x.prior ∧ (v.2>0 → v.1=x.room) := by
  obtain ⟨a,b⟩ := v
  simp [drawCredit];omega

def doorway (whenOpened employees : Nat) : AccessYear :=
   ⟨2025,(Incentives.accessibleOffice whenOpened employees).plan⟩

def otherAid : AccessYear :=
   ⟨2025,{(doorway 6 30).plan with annualCosts:=[⟨.similarServiceModificationMaterialOrEquipment,750,true⟩]}⟩

theorem two_half_bands :
    accessCredit false otherAid=some 250 ∧ accessCredit true otherAid=some 125 := by decide +kernel
end TaxLaw.ExpenseLaw
