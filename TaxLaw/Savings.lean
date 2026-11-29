import California.Personal
import TaxLaw.Options

namespace TaxLaw.HSA
open Lean TaxCode.Individual
/-! Form 8889, single account of an unmarried 2025 filer. No MSA,
    QHFD, prior-year testing failure, rollover or corrective distribution.
    Coverage at the beginning of each month already accounts for eligible
    HDHP status, Medicare enrollment and other disqualifying coverage. -/

inductive Plan where | ineligible | individual | family
  deriving Repr, ToJson, FromJson, DecidableEq

def yearly (age : Nat) (plan : Plan) : Nat :=
  match plan with
  | .ineligible => 0
  | .individual => 4300 + if age ≥ 55 then 1000 else 0
  | .family => 8550 + if age ≥ 55 then 1000 else 0

structure Account where
  coverage : List Plan
  personalContribution : Nat
  codeW : Nat
  interestEarned : Nat
  distribution : Nat
  usedForQualifiedExpenses : Nat
  /-- Qualified, state-deductible expenses paid in 2025 only. Exclude
      them from the household's federal medical expenses. -/
  eligibleStateMedical : Nat
  /-- Included, nonqualified portion received after disability,
      death or age 65. Qualification is determined on distribution dates. -/
  penaltyExceptionAmount : Nat
  deriving Repr, FromJson, ToJson

structure Effects where
  ordinaryTwelfths : Nat
  allowedTwelfths : Nat
  subjectToNextYearTestTwelfths : Nat
  deduction : Nat
  includedDistributions : Nat
  additionalTax : Nat
  stateEarningsAndEmployer : Nat
  stateMedical : Nat
  deriving Repr, ToJson

def ordinary (age : Nat) (a : Account) := (a.coverage.map (yearly age)).sum
def maximum (age : Nat) (a : Account) :=
  max (ordinary age a) (12 * yearly age (a.coverage.getLast?.getD .ineligible))

def compute (age : Nat) (a : Account) : Effects :=
  let nonmedical := a.distribution - a.usedForQualifiedExpenses
  let tested := 12*(a.personalContribution+a.codeW) - ordinary age a
  ⟨ordinary age a, maximum age a, tested, a.personalContribution, nonmedical,
    (nonmedical-a.penaltyExceptionAmount+2)/5, a.codeW + a.interestEarned, a.eligibleStateMedical⟩

theorem last_month (age : Nat) (a : Account)
    (h : a.coverage.getLast? = some .ineligible) :
    maximum age a = ordinary age a := by simp [maximum, h, yearly]

theorem exception_does_not_exclude (age : Nat) (a : Account)
    (h : a.penaltyExceptionAmount = a.distribution-a.usedForQualifiedExpenses) :
    (compute age a).additionalTax = 0 ∧
    (compute age a).includedDistributions = a.penaltyExceptionAmount := by
  simp [compute,h]

/-- Effect in the later year when the testing condition is broken.
    Units in and out are twelfths until converted to whole dollars.
    No later-year amounts enter the 2025 return. -/
def recapture (testedTwelfths : Nat) (failureWithinPeriod deathOrDisability : Bool) : Nat × Nat :=
  if failureWithinPeriod && !deathOrDisability then
    ((testedTwelfths+6)/12,(testedTwelfths+60)/120)
  else (0,0)

theorem exception_to_recapture (n : Nat) (failed : Bool) :
    recapture n failed true = (0,0) := by simp [recapture]

def calculate (h : Household) (a : Account) : Except String Effects := do
  if h.married || h.canBeClaimedAsDependent || a.coverage.length ≠ 12 ||
      a.usedForQualifiedExpenses + a.penaltyExceptionAmount > a.distribution ||
      a.eligibleStateMedical > a.usedForQualifiedExpenses then
    throw "Review HSA beneficiary, monthly eligibility, spousal allocation or distributions"
  if 12*(a.personalContribution+a.codeW) > maximum h.head.age a then
    throw "HSA excess contribution or rounding boundary. Review excess tax and corrective distributions"
  return compute h.head.age a

end TaxLaw.HSA
