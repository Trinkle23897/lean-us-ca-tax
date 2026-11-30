import TaxLaw.SponsorAndMilitarySpouse

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

structure PlanContribution where
  employee : Nat
  wages3121Cents : Nat
  matchingAndNonelective : Nat
  deriving Repr, ToJson, FromJson

-- The wage comparison takes place before rounding. Quantities in the
-- contribution ledger itself are whole return dollars.
def forPlan (x : PlanContribution) : EmployerCredit.Participant :=
  ⟨(x.wages3121Cents+99)/100,x.matchingAndNonelective,false,false⟩
theorem exact_wage_limit (p : PlanContribution) :
    (forPlan p).wages3121 ≤ 105000 ↔ p.wages3121Cents ≤ 10500000 := by
  simp only [forPlan]
  omega

structure NewPlan where
  size : PlanSize
  paid5000BeforeInitialStartupYear : Nat
  paid5000BeforeEstablishment : Nat
  totalEmployeesLastYear : Nat
  /-- Three-year lookbacks include controlled groups and predecessors.
      Test contributions or accruals for substantially the same employees. -/
  similarPlanBeforeStartupYear : Bool
  similarPlanBeforeEstablishment : Bool
  qualified4972d : Bool
  definedBenefit : Bool
  /-- Plan year 1 begins with the taxable year of effectiveness. 0 denotes
      the immediately previous taxable year. -/
  establishmentYearNumber : Nat
  electPrecedingStartupYear : Bool
  electOutOf45E : Bool
  eligibleNonHighlyPaidCount : Nat
  ordinaryNecessarySetupAndAdministration : Nat
  ordinaryNecessaryPlanEducation : Nat
  contributions : List PlanContribution
  controlledGroupAndAllPlansAggregated : Bool
  deriving Repr, ToJson, FromJson

def startupYearNumber (p : NewPlan) :=
  p.establishmentYearNumber + if p.electPrecedingStartupYear then 1 else 0
def startupWindow (p : NewPlan) := EmployerCredit.firstYears (startupYearNumber p) 3
def contributionWindow (p : NewPlan) := EmployerCredit.firstYears p.establishmentYearNumber 5
def startupEligible (p : NewPlan) :=
  p.qualified4972d && !p.similarPlanBeforeStartupYear &&
    sizePasses p.size p.paid5000BeforeInitialStartupYear false
def enhanced (p : NewPlan) := sizePasses p.size p.paid5000BeforeInitialStartupYear true
def contributionEligible (p : NewPlan) :=
  p.qualified4972d && !p.definedBenefit && !p.similarPlanBeforeEstablishment &&
    sizePasses p.size p.paid5000BeforeEstablishment false
def startupCost (p : NewPlan) :=
  if p.eligibleNonHighlyPaidCount == 0 then 0
  else p.ordinaryNecessarySetupAndAdministration+p.ordinaryNecessaryPlanEducation
def startupCeiling (p : NewPlan) :=
  if startupWindow p then max 500 (min 5000 (250*p.eligibleNonHighlyPaidCount)) else 0
def startupHalves (p : NewPlan) :=
  if startupEligible p && !p.electOutOf45E then
    min (2*startupCeiling p) ((if enhanced p then 2 else 1)*startupCost p)
  else 0

def perEmployeeCents (p : NewPlan) (e : PlanContribution) :=
  EmployerCredit.contributionCents p.establishmentYearNumber (forPlan e)
def preliminaryCents (p : NewPlan) := (p.contributions.map (perEmployeeCents p)).sum
def creditIncrease (p : NewPlan) :=
  if contributionEligible p && !p.electOutOf45E then
    preliminaryCents p * EmployerCredit.prior p.totalEmployeesLastYear
  else 0

def knownPlanFacts (p : NewPlan) :=
  p.controlledGroupAndAllPlansAggregated &&
    decide (p.contributions.map PlanContribution.employee).Nodup &&
    p.size.paid5000OrMoreLastYear ≤ p.totalEmployeesLastYear &&
    (p.electPrecedingStartupYear ||
      (p.paid5000BeforeInitialStartupYear == p.paid5000BeforeEstablishment &&
        p.similarPlanBeforeStartupYear == p.similarPlanBeforeEstablishment)) &&
    (startupYearNumber p != 1 || p.paid5000BeforeInitialStartupYear == p.size.paid5000OrMoreLastYear) &&
    (p.establishmentYearNumber != 1 || p.paid5000BeforeEstablishment == p.size.paid5000OrMoreLastYear)

theorem linked_opt_out (p : NewPlan) (h : p.electOutOf45E) :
    startupHalves p = 0 ∧ creditIncrease p = 0 := by
  simp [startupHalves,creditIncrease,h]
theorem ceiling_before_headcount (p : NewPlan) (e : PlanContribution) :
    perEmployeeCents p e ≤ 100000 ∧
    (e.wages3121Cents > 10500000 → perEmployeeCents p e = 0) := by
  unfold perEmployeeCents EmployerCredit.contributionCents
  split
  · rename_i h
    have w := (exact_wage_limit e).mp h
    omega
  · omega

-- IRS Notice 2024-2 B-1 through B-5. The two clocks have independent
-- first years, lookbacks and employee counts. Contributions continue
-- through the fifth year even where no startup credit remains.
def startupRows (p : NewPlan) : CreditRows :=
  let ok := knownPlanFacts p
  let active := ok && !p.electOutOf45E
  let start := active && startupEligible p
  let first := start && startupWindow p
  let emp := active && contributionEligible p && contributionWindow p
  let allowed := first && p.eligibleNonHighlyPaidCount > 0
  let startup := fractional start (startupHalves p) 2
  let added := fractional emp (creditIncrease p) 10000
  let count := p.eligibleNonHighlyPaidCount
  [[startup, clause (!ok && !p.electOutOf45E) False (.review "Verify prior-plan lookbacks, first-year counts, group aggregation and unique employee amounts.")],
   [money start (startupCeiling p)],
   [money first (max 500 (min 5000 (250*count)))],
   [money first 500],
   [money first (min 5000 (250*count))],
   [money first (250*count)],
   [money first 5000],
   [money (start && !startupWindow p) 0],
   [note active "Test employer eligibility in the initial year and the year claimed."],
   [note (active && sizePasses p.size p.paid5000BeforeInitialStartupYear false) "Small employer under §408(p)(2)(C)(i)."],
   [note (active && p.similarPlanBeforeStartupYear) "Substantially the same employees under a prior group or predecessor plan."],
   [note start "Apply the eligible plan and cost definitions."],
   [money first (startupCost p)],
   [money allowed p.ordinaryNecessarySetupAndAdministration],
   [money allowed p.ordinaryNecessaryPlanEducation],
   [money (first && count == 0) 0],
   [note (active && p.qualified4972d) "Eligible employer plan under §4972(d)."],
   [clause start False (.count (startupYearNumber p))],
   [note (start && !p.electPrecedingStartupYear) "Begin with the taxable year of plan effectiveness."],
   [note (start && p.electPrecedingStartupYear) "Advance the startup period one taxable year only."],
   [note active "Apply aggregation, deduction and election rules."],
   [note ok "Aggregate §52(a), (b) and §414(m), (o) employers and all plans."],
   [note active "Deny deduction to the extent of the respective allocated credits."],
   [startup],
   [added],
   [note p.electOutOf45E "Annual election forgoes both credits."],
   [clause first (¬enhanced p) (.rateBps 10000),
    clause first (enhanced p) (.rateBps 5000)],
   [added, note emp "Add qualifying matching and nonelective contributions. Exclude defined benefit plans and elective deferrals."],
   [money emp 1000],
   [clause (emp ∧ p.totalEmployeesLastYear > 50) False
     (.fractionalDollars (100*preliminaryCents p - creditIncrease p) 10000)],
   [clause emp False (.cents (preliminaryCents p))],
   [clause emp False (.rateBps (min 10000 (200*(p.totalEmployeesLastYear-50))))],
   [note (emp && p.contributions.any (·.wages3121Cents > 10500000)) "Omit contributions over the adjusted wage threshold."],
   [note emp "Count wages under §3121(a)."],
   [money emp 105000],
   [money emp 5000],
   [note emp "Use the indexed wage limit published for 2025, applying the statutory §1(f)(3) adjustment."],
   [note emp "Round the wage limit down to a multiple of $5,000."],
   [clause emp False (.rateBps (100*EmployerCredit.pensionRate p.establishmentYearNumber))],
   [note active "Test prior plans at establishment for the contribution credit. Apply size tests at establishment and in the year claimed."]]

def startupPension (cents : Nat) : NewPlan :=
  ⟨⟨52,none,none,false,false⟩,49,52,52,false,false,true,false,
   3,true,false,12,3300,300,[⟨1,cents,2000⟩],true⟩

theorem two_credit_periods_one_cent :
    let p := startupPension 10500000
    knownPlanFacts p ∧ startupHalves p = 0 ∧ creditIncrease p = 960*10000 ∧
    creditIncrease (startupPension 10500001) = 0 ∧
    startupHalves {p with electPrecedingStartupYear := false, paid5000BeforeInitialStartupYear := 52} = 3600 :=
    by decide +kernel

inductive PensionCredits where
  | retirementStartup (facts : NewPlan)
  | retirementAuto (facts : AutoPlan)
  | militaryPlan (facts : SpouseSponsor)
  deriving Repr, ToJson, FromJson

def pensionPlan : PensionCredits → Plan CreditEffect
  | .retirementStartup p => ⟨"US:45E",startupRows p⟩
  | .retirementAuto a => ⟨"US:45T",autoRows a⟩
  | .militaryPlan s => ⟨"US:45AA",spouseRows s⟩

abbrev smallPlanCreditRule := readPlan pensionPlan
theorem smallPlanCredit_cases (k : String) (x : PensionCredits) (v : Judgments CreditEffect) :
    resolve (smallPlanCreditRule k) x = some v ↔ permits (smallPlanCreditRule k) x v :=
  prescribed_effect _ _ _

end TaxLaw.BusinessCreditsLaw
