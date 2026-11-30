import TaxLaw.BusinessCreditEffects
import TaxLaw.BenefitsCredits

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw

-- Employee counts include the applicable related employers and leased employees.
-- §408(p)(2)(C)(i)(II) affords a two-year grace period after an eligible year.
-- §45AA(c) cites only (i)(I).
structure PlanSize where
  paid5000OrMoreLastYear : Nat
  yearsSinceEligibleAt100 : Option Nat
  yearsSinceEligibleAt50 : Option Nat
  maintainedPlanAtLeastOneYear : Bool
  failureDueToAcquisitionDispositionOrSimilarTransaction : Bool
  deriving Repr, ToJson, FromJson

def withinGrace (s : PlanSize) (smaller : Bool) :=
  let elapsed := if smaller then s.yearsSinceEligibleAt50 else s.yearsSinceEligibleAt100
  s.maintainedPlanAtLeastOneYear && !s.failureDueToAcquisitionDispositionOrSimilarTransaction &&
    elapsed.any (fun n => n = 1 || n = 2)
def sizePasses (s : PlanSize) (firstCount : Nat) (smaller : Bool) :=
  let limit := if smaller then 50 else 100
  firstCount ≤ limit && (s.paid5000OrMoreLastYear ≤ limit || withinGrace s smaller)

structure AutoPlan where
  size : PlanSize
  paid5000BeforeFirstCreditYear : Nat
  /-- 1 is the first year with any §414(w)(3) arrangement in a sponsored
      §4972(d) plan. 0 means the period has yet to begin. -/
  arrangementYear : Nat
  sameArrangementAndPlanIncludingQualifiedTransfer : Bool
  deriving Repr, ToJson, FromJson

def autoSize (a : AutoPlan) := sizePasses a.size a.paid5000BeforeFirstCreditYear false
def autoWindow (a : AutoPlan) := EmployerCredit.firstYears a.arrangementYear 3
def autoAmount (a : AutoPlan) :=
  if autoSize a && autoWindow a && a.sameArrangementAndPlanIncludingQualifiedTransfer then 500 else 0

def autoRows (a : AutoPlan) : CreditRows :=
  let ok := autoSize a
  let period := autoWindow a
  let same := a.sameArrangementAndPlanIncludingQualifiedTransfer
  [[money ok (autoAmount a)],
   [clause (ok ∧ period) (¬same) (.dollars 500)],
   [money (ok && (!period || !same)) 0],
   [note ok "One three-year period per eligible employer."],
   [note period "First tax year with an eligible automatic contribution arrangement and the two succeeding years."],
   [note (!same) "No credit this year. The clock continues."],
   [note ok "Eligible employer under §408(p)(2)(C)(i)."]]

structure MilSpousePlan where
  qualified414iOfEmployer : Bool
  maximumMonthsToEligibility : Nat
  immediateMatchAtLeastTwoYearComparator : Bool
  immediatelyNonforfeitableEmployerBenefits : Bool
  deriving Repr, ToJson, FromJson

def eligibleSpousePlan (p : MilSpousePlan) :=
  p.qualified414iOfEmployer && p.maximumMonthsToEligibility ≤ 2 &&
    p.immediateMatchAtLeastTwoYearComparator && p.immediatelyNonforfeitableEmployerBenefits

structure SpouseParticipation where
  employee : Nat
  married7703AtHire : Bool
  spouseActiveDutyAtHire : Bool
  uniformedMemberConfirmed : Bool
  membershipCertificationWithNameRankAndBranch : Bool
  highlyCompensated414q : Bool
  firstParticipationYearOrdinal : Nat
  /-- Participating plans during 2025 and amounts contributed by the employer,
      excluding §402(g)(3) elective deferrals. -/
  plans : List (MilSpousePlan × Nat)
  deriving Repr, ToJson, FromJson

def marriedToMember (s : SpouseParticipation) :=
  s.married7703AtHire && s.spouseActiveDutyAtHire &&
    (s.uniformedMemberConfirmed || s.membershipCertificationWithNameRankAndBranch)

def spouseParticipant (s : SpouseParticipation) : EmployerCredit.Participant :=
  let plans := s.plans.filter fun p => eligibleSpousePlan p.1
  ⟨0, (plans.map Prod.snd).sum, marriedToMember s && !s.highlyCompensated414q &&
    EmployerCredit.firstYears s.firstParticipationYearOrdinal 3, !plans.isEmpty⟩

def participantCredit (s : SpouseParticipation) := EmployerCredit.spouseCredit (spouseParticipant s)
theorem single_cap_across_plans (s : SpouseParticipation) :
    participantCredit s ≤ 500 ∧ (0 < participantCredit s → 200 ≤ participantCredit s) := by
  unfold participantCredit EmployerCredit.spouseCredit
  split <;> omega

structure SpouseSponsor where
  size : PlanSize
  employees : List SpouseParticipation
  combinedEmployers414AndAllPlans : Bool
  deriving Repr, ToJson, FromJson

def spouseKnown (y : SpouseSponsor) :=
  y.combinedEmployers414AndAllPlans && decide (y.employees.map SpouseParticipation.employee).Nodup
def spouseSize (y : SpouseSponsor) := decide (y.size.paid5000OrMoreLastYear ≤ 100)
def spouseTotal (y : SpouseSponsor) :=
  if spouseSize y then (y.employees.map participantCredit).sum else 0

def spouseRows (y : SpouseSponsor) : CreditRows :=
  let ok := spouseKnown y
  let small := spouseSize y
  let active := ok && small
  let someWorker := fun (f : SpouseParticipation → Bool) => active && y.employees.any f
  let somePlan := fun (f : MilSpousePlan → Bool) => someWorker (fun s => s.plans.any fun p => f p.1)
  let base := 200*(y.employees.filter (fun s => 0 < participantCredit s)).length
  [[clause ok (¬small) (.dollars (spouseTotal y)),
    clause (¬ok) False (.review "Combine related employers, all eligible plans and each employee's receipts.")],
   [money active base],
   [money active (spouseTotal y - base)],
   [note (someWorker (fun s => EmployerCredit.firstYears s.firstParticipationYearOrdinal 3))
     "Participation year and two succeeding employer tax years."],
   [note active "Employee count met under §408(p)(2)(C)(i)(I)."],
   [note active "Test military spouse status on the first day of employment."],
   [note (someWorker marriedToMember) "Marriage and active duty. May rely on complete name, rank and service-branch certification of membership."],
   [note (someWorker (·.highlyCompensated414q)) "Exclude highly compensated employees."],
   [note (somePlan eligibleSpousePlan) "Eligible defined contribution plan."],
   [note (somePlan (·.maximumMonthsToEligibility ≤ 2)) "Participation eligibility within two months of employment."],
   [note (somePlan eligibleSpousePlan) "Both immediate rights required by plan terms."],
   [note (somePlan (·.immediateMatchAtLeastTwoYearComparator)) "Employer contributions at least those for a similar nonmilitary participant after two years."],
   [note (somePlan (·.immediatelyNonforfeitableEmployerBenefits)) "Immediate nonforfeitability of employer benefits."],
   [note ok "Treat related persons under §414(b), (c), (m) or (o) as one employer."]]

def expandedSponsor : PlanSize := ⟨101,some 2,none,true,false⟩
def automaticThirdYear : AutoPlan := ⟨expandedSponsor,100,3,true⟩
def twoMilitaryPlans (year : Nat) : SpouseSponsor :=
  let plan := MilSpousePlan.mk true 2 true true
  let person := SpouseParticipation.mk 1 true true false true false year [(plan,250),(plan,125)]
  ⟨⟨100,none,none,false,false⟩,[person],true⟩

theorem distinct_grace_and_clock :
    autoAmount automaticThirdYear = 500 ∧
    autoAmount {automaticThirdYear with arrangementYear := 4} = 0 ∧
    spouseTotal (twoMilitaryPlans 3) = 500 ∧ spouseTotal (twoMilitaryPlans 4) = 0 ∧
    spouseTotal {(twoMilitaryPlans 3) with size := expandedSponsor} = 0 := by decide +kernel

end TaxLaw.BusinessCreditsLaw
