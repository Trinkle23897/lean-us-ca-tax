import TaxLaw.AccessOnScheduleC
namespace TaxLaw.ExpenseLaw
open Lean
open Research (recognized Schedule)
deriving instance Repr, ToJson, FromJson for Schedule

inductive ResearchLaw where
  | beforeTCJA | tcja | domestic | foreign
  deriving Repr, DecidableEq

/-- Annual edition and place of performance identify the
    applicable version of §174. Spending after credit offsets,
    outside land, depreciable/depletable acquisitions and
    mineral exploration. Depreciation or depletion for use
    in the research can itself be a research cost. -/
structure Experiment where
 schedule : Schedule
 statusAfterDisposition : Bool
 satisfiesOldReasonablenessAndExpenseMethod : Bool
 deferralCapitalizableNon167Non611 : Bool
 taxYearOfCost : Nat
 deferralElectedFrom : Nat
 timelyDeferralAdheredOrChangeApproved : Bool
 deriving Repr, ToJson, FromJson

def meetsElection (x : Experiment) :=
 !x.schedule.electDeferralMonths.isSome ||
    (Research.electionOK x.schedule && x.deferralCapitalizableNon167Non611 &&
      x.timelyDeferralAdheredOrChangeApproved && x.deferralElectedFrom≤x.taxYearOfCost)

def electionReady (w : ResearchLaw) (x : Experiment) : Bool :=
 match w with
 | .domestic => x.taxYearOfCost≥2025 && !x.schedule.outsideUSPossessions && meetsElection x
 | .foreign => x.taxYearOfCost≥2025 && x.schedule.outsideUSPossessions
 | .tcja => x.taxYearOfCost≥2022 && x.taxYearOfCost≤2024
 | .beforeTCJA => x.satisfiesOldReasonablenessAndExpenseMethod && meetsElection x

def recoveredResearch (w : ResearchLaw) (x : Experiment) :=
 let f := x.schedule
 match w with
 | .tcja => recognized f.basisAfterCredit (if f.outsideUSPossessions then 180 else 60)
     f.monthsSinceMidpoint
 | .beforeTCJA => Research.accumulated true f
 | .domestic | .foreign => Research.accumulated false f

/-- Under the old law a disposal may raise separate loss
    and basis issues. Do not infer disposal consequences
    for the elective methods from the forced schedules. -/
def experimentCost (w : ResearchLaw) (x : Experiment) :=
 if !(Research.usable x.schedule && electionReady w x) ||
        (x.statusAfterDisposition && (w==.beforeTCJA || w==.domestic)) then none
 else
   let n := recoveredResearch w x
   some (n,x.schedule.basisAfterCredit-n)

def OptionalMethod (x : Experiment) (deducted : Nat) :=
  let f := x.schedule
  (f.electDeferralMonths=none ∧ deducted=f.basisAfterCredit) ∨
  (∃ n, f.electDeferralMonths=some n ∧ n≥60 ∧
     x.deferralCapitalizableNon167Non611 ∧ x.timelyDeferralAdheredOrChangeApproved ∧
     x.deferralElectedFrom≤x.taxYearOfCost ∧
     deducted=recognized f.basisAfterCredit n f.monthsSinceFirstBenefit)

def ResearchCharge (w : ResearchLaw) (x : Experiment) (v : Nat × Nat) :=
  let f := x.schedule
  Research.usable f ∧ v.1+v.2=f.basisAfterCredit ∧ match w with
   | .beforeTCJA => ¬x.statusAfterDisposition ∧ x.satisfiesOldReasonablenessAndExpenseMethod ∧
                      OptionalMethod x v.1
   | .tcja => x.taxYearOfCost≥2022 ∧ x.taxYearOfCost≤2024 ∧
       v.1=recognized f.basisAfterCredit (if f.outsideUSPossessions then 180 else 60) f.monthsSinceMidpoint
   | .domestic => x.taxYearOfCost≥2025 ∧ ¬f.outsideUSPossessions ∧
                     ¬x.statusAfterDisposition ∧ OptionalMethod x v.1
   | .foreign => x.taxYearOfCost≥2025 ∧ f.outsideUSPossessions ∧
                     v.1=recognized f.basisAfterCredit 180 f.monthsSinceMidpoint

theorem recovered_bound (b n m : Nat) : recognized b n m ≤ b := by
 unfold recognized;grind

theorem elective_method (x : Experiment) (d : Nat) :
   (meetsElection x ∧ Research.accumulated true x.schedule=d) ↔ OptionalMethod x d := by
 cases h : x.schedule.electDeferralMonths <;>
   simp [meetsElection,Research.electionOK,Research.accumulated,OptionalMethod,h] <;> grind

theorem expense_over_time (w : ResearchLaw) (x : Experiment) (p : Nat × Nat) :
  experimentCost w x=some p ↔ ResearchCharge w x p := by
  obtain ⟨a,b⟩ := p
  have lim (state : Bool) : Research.accumulated state x.schedule≤x.schedule.basisAfterCredit := by
     cases h : x.schedule.electDeferralMonths <;> simp [Research.accumulated,h] <;> grind [recovered_bound]
  cases w <;> cases h : x.schedule.outsideUSPossessions <;>
    simp [experimentCost,ResearchCharge,←elective_method,electionReady,recoveredResearch,h] <;>
      grind [Research.accumulated,recovered_bound]

theorem no_disposal_write_off (x : Experiment) :
   experimentCost .foreign {x with statusAfterDisposition:=true}=experimentCost .foreign x := by
    simp [experimentCost,electionReady,recoveredResearch]

def projectYear (year : Nat) (overseas : Bool) (deferred : Option Nat := none) : Experiment :=
   ⟨⟨true,false,overseas,30000,deferred,4,6⟩,false,true,true,year,year,true⟩
end TaxLaw.ExpenseLaw
