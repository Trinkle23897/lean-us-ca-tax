import TaxLaw.SupportedEmploymentYear
namespace TaxLaw.StateCreditLaw
open Lean
inductive Unemployment where
 | belowFourWeeks | fourWeeksToSixMonths | atLeastSixMonths
 deriving DecidableEq,Repr,ToJson,FromJson

/-- Unemployment is measured in the year ending on hire.
    A local agency certification of qualifying unemployment benefits
    is an alternative under 51(d)(13)(D). -/
structure Veteran where
  activeNontrainingDays : Nat
  disabilityDischarge : Bool
  extendedDutyInLast60 : Bool
  snapThreeMonthsEndingInLast12 : Bool
  serviceConnectedCompensation : Bool
  releaseWithinYear : Bool
  unemployment : Unemployment
  certifiedBenefits : Unemployment
  deriving Repr,ToJson,FromJson

def veteran (x : Veteran) : Nat :=
  if (x.activeNontrainingDays≤180 && !x.disabilityDischarge) || x.extendedDutyInLast60 then 0
  else if x.unemployment==.atLeastSixMonths || x.certifiedBenefits==.atLeastSixMonths
    then if x.serviceConnectedCompensation then 24000 else 14000
  else if x.serviceConnectedCompensation && x.releaseWithinYear then 12000
  else if x.unemployment==.fourWeeksToSixMonths || x.certifiedBenefits==.fourWeeksToSixMonths ||
      x.snapThreeMonthsEndingInLast12 then 6000 else 0

def qualifyingService (x : Veteran) : Prop :=
   (180<x.activeNontrainingDays ∨ x.disabilityDischarge) ∧ ¬x.extendedDutyInLast60

def longSpell (x : Veteran) : Prop :=
   x.unemployment=.atLeastSixMonths ∨ x.certifiedBenefits=.atLeastSixMonths
def recentDisability (x : Veteran) : Prop :=
   x.releaseWithinYear ∧ x.serviceConnectedCompensation
def basicVeteran (x : Veteran) : Prop :=
   x.unemployment=.fourWeeksToSixMonths ∨ x.certifiedBenefits=.fourWeeksToSixMonths ∨
     x.snapThreeMonthsEndingInLast12

theorem veteran_limits (x : Veteran) (n : Nat) :
    some (veteran x)=some n ↔
     (¬qualifyingService x ∧ n=0) ∨ (qualifyingService x ∧
      ((longSpell x ∧ n=if x.serviceConnectedCompensation then 24000 else 14000) ∨
       (¬longSpell x ∧ recentDisability x ∧ n=12000) ∨
       (¬longSpell x ∧ ¬recentDisability x ∧
          ((basicVeteran x ∧ n=6000) ∨ (¬basicVeteran x ∧ n=0))))) := by
  simp [veteran,qualifyingService,longSpell,recentDisability,basicVeteran];grind

inductive Community where
  | empowerment | enterprise | renewal
  | county (outsideMSA lost1990to94 lost1995to99 : Bool) | elsewhere
  deriving Repr,ToJson,FromJson
def qualifyingAddress (summer : Bool) : Community → Bool
  | .county out first second => !summer && out && first && second
  | .elsewhere => false
  | _ => true

/-- One certified category. After recertification under another group
    the summer 90-day limit is superseded. Address and service-period
    exclusions apply to each payroll item. -/
inductive WOTCGroup where
  | iva (monthsInLast18 : Nat)
  | veteran (record : Veteran)
  | felony (stateOrFederal lastConvictionOrReleaseWithinYear : Bool)
  | community (ageOnHire : Nat) (abode : Community)
  | rehabilitation (substantialHandicap qualifyingReferralDuringOrAfter : Bool)
  | summer (ageAtLaterOfHireAndMay : Nat) (abode : Community) (firstInSelected90Days : Bool)
  | snap (ageOnHire : Nat) (allSix : Bool) (monthsInFive : Nat) (lostUnder6o : Bool)
  | ssi (monthEndsInLast60 : Bool)
  | family (continuous18 first18After1997WithinTwoYears maximumDurationCutoffWithinTwoYears : Bool)
  | unemployed (consecutiveWeeks : Nat) (includedCompensation : Bool)
  | outside
  deriving Repr,ToJson,FromJson

def wageLimit : WOTCGroup → Nat
 | .iva n => if n≥9 then 6000 else 0
 | .veteran x => veteran x
 | .felony a r | .rehabilitation a r => if a && r then 6000 else 0
 | .community n a => if 18≤n && n<40 && qualifyingAddress false a then 6000 else 0
 | .summer n a first => if first && n≥16 && n<18 && qualifyingAddress true a then 3000 else 0
 | .snap a all m lost => if 18≤a && a<40 && (all || (lost && m≥3)) then 6000 else 0
 | .ssi b => if b then 6000 else 0
 | .family a b c => if a || b || c then 10000 else 0
 | .unemployed w u => if w≥27 && u then 6000 else 0
 | .outside => 0

def classAndLimit : WOTCGroup → Prop × Nat
 | .iva n => (9≤n,6000)
 | .veteran x => (qualifyingService x ∧ (longSpell x ∨ recentDisability x ∨ basicVeteran x),veteran x)
 | .felony a r | .rehabilitation a r => (a ∧ r,6000)
 | .community n a => (18≤n ∧ n≤39 ∧ qualifyingAddress false a,6000)
 | .summer n a f => ((n=16 ∨ n=17) ∧ qualifyingAddress true a ∧ f,3000)
 | .snap a all m lost => (18≤a ∧ a≤39 ∧ (all ∨ (m≥3 ∧ lost)),6000)
 | .ssi b => (b,6000)
 | .family a b c => (a ∨ b ∨ c,10000)
 | .unemployed w u => (u ∧ 27≤w,6000)
 | .outside => (False,0)

theorem eligible_base (x : WOTCGroup) (v : Nat) :
    some (wageLimit x)=some v ↔
      ((classAndLimit x).1 ∧ v=(classAndLimit x).2) ∨ (¬(classAndLimit x).1 ∧ v=0) := by
  have vv (p : Veteran) := (veteran_limits p (veteran p)).mp rfl
  cases x <;> simp [wageLimit,classAndLimit] <;> grind
end TaxLaw.StateCreditLaw
