import TaxLaw.SourceReading
import TaxLaw.Households
namespace TaxLaw.Payroll
open Lean SourceReading TaxCode.Individual

-- Whole dollars of annual remuneration. Round once to cents. Distinct
-- W-2 employers use distinct wage bases unless a continuity rule applies.
def tax (dollars bp : Nat) := (dollars * bp + 50) / 100
def dollars (cents : Nat) := (cents+50)/100
structure Continuity where
  substantiallyAllAssetsOrUnit : Bool
  employedImmediatelyBeforeAndAfter : Bool
  sameCalendarYearPredecessorCovered : Nat
  ownPrior : Nat
  current : Nat
  deriving Repr, ToJson, FromJson
def prior (u : Continuity) := u.ownPrior + if u.substantiallyAllAssetsOrUnit &&
  u.employedImmediatelyBeforeAndAfter then u.sameCalendarYearPredecessorCovered else 0
def subjectBase (limit : Nat) (u : Continuity) := min u.current (limit-prior u)
def ssWages : Article "US:3121" :=
  ⟨direct (fun _ : Continuity => true) (fun u => (subjectBase 176100 u,u.current))⟩
theorem continuing_cap (top : Nat) (u : Continuity) :
    min (prior u) top + subjectBase top u = min (prior u + u.current) top := by
  unfold subjectBase; omega
theorem interrupted (u : Continuity) (family : u.employedImmediatelyBeforeAndAfter = false) :
    prior u = u.ownPrior := by simp [prior,family]

def basic (u : Wages.W2) := tax (min 176100 u.oasdi) 620 + tax u.medicare 145
def excess (f : Filing) (covered : Nat) := tax (covered - (A.amtThreshold f).toNat) 90
def employee : Article "US:3101" :=
  ⟨direct (fun _ : Filing × Wages.Earners => true)
    (fun (f,x) => basic x.first + basic x.spouse + excess f (Wages.medicare x))⟩
def collectAdditional (previous now : Nat) :=
  Wages.cumulativeWithholding (previous+now)-Wages.cumulativeWithholding previous
def deduction : Article "US:3102" :=
  ⟨direct (fun _ : Continuity => true)
     (fun u => basic ⟨subjectBase 176100 u,u.current⟩ + collectAdditional (prior u) u.current)⟩
def imposed : Article "US:3111" :=
  ⟨direct (fun _ : Continuity => true)
    (fun u => basic ⟨subjectBase 176100 u,u.current⟩)⟩
theorem extra_collected_once (previous now : Nat) :
    collectAdditional previous now + Wages.cumulativeWithholding previous =
       Wages.cumulativeWithholding (previous+now) := by
  simp only [collectAdditional,Wages.cumulativeWithholding]; omega

-- Annual ordinary covered pay with no separate adjustments. An employer
-- overcollection belongs in the employer-correction path. The special
-- credit is computed per recipient, never using joint pay.
structure SSOver where
  regularEmployeeCents : Nat
  specialCreditCents : Nat
  recoverFromPayersCents : Nat
  deriving DecidableEq, Repr, ToJson
def recover (heldCentsByDistinctEmployer : List Nat) : SSOver :=
  let proper := (heldCentsByDistinctEmployer.map (min 1091820)).sum
  ⟨min 1091820 proper,proper-1091820,heldCentsByDistinctEmployer.sum-proper⟩
def refund : Article "US:6413" :=
  ⟨direct (fun xs : List Nat => !xs.isEmpty) recover⟩
theorem refund_split (xs : List Nat) :
    (recover xs).regularEmployeeCents + (recover xs).specialCreditCents +
      (recover xs).recoverFromPayersCents = xs.sum := by
  have t : (xs.map (min 1091820)).sum ≤ xs.sum := by
    induction xs with
    | nil => simp
    | cons a as ih => simp only [List.map_cons,List.sum_cons]; omega
  unfold recover; dsimp; omega
theorem claim_against_payer (n : Nat) :
    (recover [n]).specialCreditCents = 0 ∧
    (recover [n]).recoverFromPayersCents = n-1091820 := by simp [recover]; omega

end TaxLaw.Payroll
