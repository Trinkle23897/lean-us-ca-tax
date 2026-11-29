import TaxLaw.SourceReading
import TaxLaw.Savings

namespace TaxLaw.Medical
open SourceReading Lean

/-- 2025, first day of a month. Compliance also requires tests
    beyond the numeric deductible and in-network OOP bounds. -/
structure Month where
  coverage : HSA.Plan
  deductible : Nat
  maximumOOP : Nat
  otherPlanTestsSatisfied : Bool
  medicareOrDisqualifyingCoverage : Bool
  deriving Repr, FromJson, ToJson

def hdhp (msa : Bool) (m : Month) :=
  let family := m.coverage == .family
  let low := if msa then (if family then 5700 else 2850) else (if family then 3300 else 1650)
  let high := if family then 8550 else 4300
  let maxOOP := if msa then (if family then 10500 else 5700) else (if family then 16600 else 8300)
  m.coverage != .ineligible && m.otherPlanTestsSatisfied && !m.medicareOrDisqualifyingCoverage &&
    low ≤ m.deductible && (!msa || m.deductible ≤ high) && m.maximumOOP ≤ maxOOP

def classify (m : Month) : HSA.Plan := if hdhp false m then m.coverage else .ineligible

structure Joint where
  ageA : Nat
  ageB : Nat
  fullYearEligibleA : Month
  fullYearEligibleB : Month
  MSAa : Nat
  MSAb : Nat
  agreeFirstSpouseSharesDollars : Option Nat
  deriving Repr, FromJson, ToJson

def family (x : Joint) := x.fullYearEligibleA.coverage == .family || x.fullYearEligibleB.coverage == .family
def shared (x : Joint) := 8550-x.MSAa-x.MSAb
def first (x : Joint) := x.agreeFirstSpouseSharesDollars.getD (shared x / 2)
def wholeYear (x : Joint) :=
  hdhp false x.fullYearEligibleA && hdhp false x.fullYearEligibleB &&
    (if family x then x.MSAa+x.MSAb ≤ 8550 && first x ≤ shared x &&
       (x.agreeFirstSpouseSharesDollars.isSome || shared x % 2 == 0)
     else x.MSAa ≤ 4300 && x.MSAb ≤ 4300 && x.agreeFirstSpouseSharesDollars.isNone)

def catchUp (age : Nat) := if age ≥ 55 then 1000 else 0
def split (x : Joint) : Nat × Nat :=
  let (a,b) := if family x then (first x,shared x-first x) else (4300-x.MSAa,4300-x.MSAb)
  (a+catchUp x.ageA,b+catchUp x.ageB)

theorem shared_only_once (x : Joint) (w : wholeYear x = true) (h : family x = true) :
    (split x).1 + (split x).2 + x.MSAa + x.MSAb = 8550 + catchUp x.ageA + catchUp x.ageB := by
  simp only [wholeYear,h,↓reduceIte,Bool.and_eq_true,decide_eq_true_eq] at w
  simp only [split,h,↓reduceIte,shared] at *; omega

inductive HSARequest
  | separate (h : TaxCode.Individual.Household) (a : HSA.Account)
  | month (m : Month)
  | joint (both : Joint)
  | testPeriod (testedTwelfths : Nat) (failure exception : Bool)
  | room (limit paidByEmployer fundedFromIRA : Nat)

inductive HSAEffect
  | separate (s : Option HSA.Effects)
  | plan (m : HSA.Plan)
  | jointLimit (limits : Nat × Nat)
  | recaptureAndTax (values : Nat × Nat)
  | personalRoom (dollars : Nat)

def admissible : HSARequest → Bool
  | .separate h a => (HSA.calculate h a).toOption.isSome
  | .joint x => wholeYear x
  | _ => true

def policy : HSARequest → HSAEffect
  | .separate h a => .separate (HSA.calculate h a).toOption
  | .month m => .plan (classify m)
  | .joint x => .jointLimit (split x)
  | .testPeriod n f e => .recaptureAndTax (HSA.recapture n f e)
  | .room a b c => .personalRoom (a-b-c)

def health : Article "US:223" := ⟨direct admissible policy⟩

structure Archer where
  legacyOrNewMSAEmployerAndSmallOrSelfEmployed : Bool
  coverage : List Month
  claimable : Bool
  eligibleCompensationWithoutCommunityProperty : Nat
  own : Nat
  employerExcludedForSelfOrCoveredSpouse : Nat
  distribution : Nat
  medical : Nat
  after65DeathOrDisability : Nat
  deriving Repr, FromJson, ToJson

def fraction (m : Month) :=
  if hdhp true m then m.deductible * (if m.coverage == .family then 75 else 65) else 0

def contributionCeiling1200ths (a : Archer) :=
  if a.claimable || a.employerExcludedForSelfOrCoveredSpouse > 0 ||
      !a.legacyOrNewMSAEmployerAndSmallOrSelfEmployed then 0
  else min (1200*a.eligibleCompensationWithoutCommunityProperty) ((a.coverage.map fraction).sum)

def validMSA (a : Archer) :=
  a.coverage.length == 12 && a.own*1200 ≤ contributionCeiling1200ths a &&
    a.medical + a.after65DeathOrDisability ≤ a.distribution

structure Return where
  deductible : Nat
  taxable : Nat
  addFederal : Nat
  addCalifornia : Nat
  deriving Repr, ToJson, DecidableEq

def assess (a : Archer) : Return :=
  let income := a.distribution-a.medical
  let base := income-a.after65DeathOrDisability
  ⟨a.own,income,(base+2)/5,(base+4)/8⟩

theorem no_personal_with_employer (a : Archer) (v : validMSA a = true)
    (e : 0 < a.employerExcludedForSelfOrCoveredSpouse) :
    (assess a).deductible = 0 := by
  simp [validMSA,contributionCeiling1200ths,e] at v
  simp only [assess]; grind

def archer : Article "US:220" := ⟨direct validMSA (fun a =>
  let x := assess a; (x.deductible,x.taxable,x.addFederal))⟩
def archerCA : Article "CA:17215" := ⟨direct validMSA (fun a =>
  let x := assess a; (x.deductible,x.taxable,x.addCalifornia))⟩
def employerYear : Article "CA:24343.3" :=
  ⟨direct (fun p : Bool × Date => p.1 && p.2.valid) (fun p => p.2.year)⟩

end TaxLaw.Medical
