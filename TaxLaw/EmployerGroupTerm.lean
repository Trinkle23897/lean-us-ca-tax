import TaxLaw.LifeCoverage
import TaxLaw.EmploymentContributions
import TaxLaw.TimeGrantedToFile

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)
open ReceiptsLaw (ParticipationTest CharityPortion Church considered79 maintained notCounted imputed)

/-- Supply the entire tested population when using a roster. The
    regulation's former-employee grouping is tested separately.
    Omitting an eligible person takes an affirmative election. -/
structure InsuredStaff where
  status : ParticipationTest
  omitFromTest : Bool
  deriving Repr, ToJson, FromJson

structure EmployerTerm where
  level : Remuneration.Life
  firstMonth : Nat := 1
  former : Bool := false
  keyWhenLeft : Bool := false
  testFormerSeparately : Bool := false
  roster : Option (List InsuredStaff) := none
  church : Option Church := none
  beneficiaries : List CharityPortion := []
  section125Route : Bool := false
  relatedByUniformCompensation : Bool := false
  /-- Whole-month coverage at one level. Beneficiary portions are
      disjoint and included in the face amount. Both premium figures
      are for same-year nonexcluded term insurance only. -/
  qualifiesAndAmountsVerified : Bool
  deriving Repr, ToJson, FromJson

def countStaff (x : EmployerTerm) (allPeople : List InsuredStaff) : List InsuredStaff :=
  allPeople.filter (fun s =>
    !s.omitFromTest && (!x.testFormerSeparately || s.status.former == x.former))

def testedParticipants (x : EmployerTerm) : Option Remuneration.Participation := do
  let p := x.level.plan
  let plan := {p with churchExempt := x.church.any maintained}
  guard (x.church.isSome || !p.churchExempt)
  match x.roster with
  | none => pure plan
  | some allPeople =>
    guard (allPeople.all (fun s => (!s.omitFromTest || (considered79 s.status).1) &&
      (!s.status.former || s.status.separateByRegulation == x.testFormerSeparately)))
    let counted := countStaff x allPeople
    let taking := counted.filter (·.status.inPlan)
    let ordinary := taking.filter (fun s => !(considered79 s.status).2.2)
    return {plan with employees := counted.length, participants := taking.length, nonKey := ordinary.length}

def insuredTerm (x : EmployerTerm) : Option Remuneration.Life := do
  let y := x.level
  guard (x.qualifiesAndAmountsVerified && x.firstMonth > 0 && y.fullMonths > 0 &&
    x.firstMonth+y.fullMonths ≤ 13 && (x.former || !y.terminatedAndDisabled) &&
    (x.beneficiaries.map (·.portion)).sum ≤ y.coverage)
  let p ← testedParticipants x
  guard (p.nonKey ≤ p.participants && p.participants ≤ p.employees)
  let coverage := y.coverage-(x.beneficiaries.map notCounted).sum
  let key := y.keyEmployee416 || (x.former && x.keyWhenLeft)
  let active := Remuneration.inScope y && coverage > 0
  return {y with
    plan := p,coverage,keyEmployee416 := key,
    actualCostCents := if active then y.actualCostCents else 0,
    afterTaxEmployeeCents := if active then y.afterTaxEmployeeCents else 0}

def lifeReportCents (x : EmployerTerm) : Option Nat := do
  let y ← insuredTerm x
  let cost ← imputed y
  return (cost+5)/10

/-- §6052 prices each employer separately. Under §79 the worker
    gets one $50,000 exclusion per period of actual coverage.
    Retain tenths of cents until after the annual premium offset.
    Combining different discriminatory plans needs allocation. -/
structure EmployeeTermCost where
  statementsCents : List Nat
  annualCents : Nat
  adjustWagesCents : Int
  deriving Repr, DecidableEq, ToJson

def combinedTermCents (contracts : List EmployerTerm) (single : Nat) : Option Nat := do
  if contracts.length ≤ 1 then return single
  let policies ← contracts.mapM insuredTerm
  let age := (← policies.head?).age
  let active := (contracts.zip policies).filter (fun (_,p) => Remuneration.inScope p && p.coverage > 0)
  guard (policies.all (·.age == age) && active.all (fun (_,p) => !Remuneration.favored p))
  let monthly := (List.range 12).map (fun m =>
    let running := active.filter (fun (x,p) => x.firstMonth ≤ m+1 && m+1 < x.firstMonth+p.fullMonths)
    let amount := (running.map (fun (_,p) => p.coverage)).sum
    ((amount-50000+50)/100)*Remuneration.rate age)
  let paid := (active.map (fun (_,p) => p.afterTaxEmployeeCents)).sum
  return (monthly.sum+5)/10-paid

def workerTermCost (contracts : List EmployerTerm) : Option EmployeeTermCost := do
  let employerPrices ← contracts.mapM lifeReportCents
  let worker ← combinedTermCents contracts employerPrices.sum
  return ⟨employerPrices,worker,(worker:Int)-employerPrices.sum⟩

theorem employee_pays_on_adjusted_group_value (xs : List EmployerTerm) (a : EmployeeTermCost)
    (h : workerTermCost xs = some a) :
    (a.statementsCents.sum:Int) + a.adjustWagesCents = a.annualCents := by
  cases e : xs.mapM lifeReportCents with
  | none => simp [workerTermCost,e] at h
  | some amounts =>
    cases c : combinedTermCents xs amounts.sum with
    | none => simp [workerTermCost,e,c] at h
    | some worker =>
      simp [workerTermCost,e,c] at h
      subst a
      dsimp
      omega

def termRules (x : EmployerTerm) : CreditRows :=
  let result := insuredTerm x
  let y := result.getD x.level
  let p := y.plan
  let ok := result.isSome
  let active := ok && Remuneration.inScope y && y.coverage > 0
  let test := ok && !p.churchExempt
  let favored := active && Remuneration.favored y
  let staff := x.roster.getD []
  let omitted := staff.filter (·.omitFromTest)
  let employees : Bool := test && 100*p.participants ≥ 70*p.employees
  let ordinary : Bool := test && 100*p.nonKey ≥ 85*p.participants
  let approved := test && p.approvalOr125
  let nondiscriminatory := Remuneration.nondiscriminatory p
  let tab := ((y.coverage+50)/100)*Remuneration.rate y.age*y.fullMonths
  let pious := x.church.any (·.planAndEmployees414eRead501c3)
  let medical := x.church.any (·.medical170b1AiiiOrSimilar501c3)
  let removed := (x.beneficiaries.map notCounted).sum
  [[fractional ok ((imputed y).getD 0) 1000,
    requireReview (!ok) "Verify the group plan, §416 status, covered period and annual premium allocation"],
   [money (active && !favored) (min y.coverage 50000)],[payInCents active y.afterTaxEmployeeCents],
   [note (ok && (!active || removed > 0)) "Exclude covered exceptions before pricing"],
   [note (ok && y.terminatedAndDisabled) "After termination with §72(m)(7) disability"],
   [money ok removed],
   [money ok ((x.beneficiaries.filter (·.employerDirectOrIndirect)).map notCounted).sum],
   [money ok ((x.beneficiaries.filter (·.soleRecipient170c)).map notCounted).sum],
   [note (ok && removed > 0) "Beneficiary throughout the period"],
   [note (ok && y.under72m3 && !y.paidFrom420e4) "Contract valued under §72(m)(3)"],
   [payInCents active (Remuneration.rate y.age),note active "Table I per $1,000 per month at year-end age"],
   [note (test && !nondiscriminatory) "Discriminatory plan"],
   [money favored 0],[fractional favored (max tab (10*y.actualCostCents)) 1000],
   [payInCents favored y.actualCostCents],[fractional favored tab 1000],
   [note (test && nondiscriminatory) "Both participation and benefit tests met"],
   [note (employees || ordinary || approved) "Eligibility passes"],
   [note (test && p.uniformBenefits) "Key benefits available to other participants"],
   [countWhen test p.employees],[countWhen employees p.participants],[countWhen ordinary p.nonKey],
   [note (approved && !x.section125Route) "Approved classification"],
   [note (approved && x.section125Route) "Cafeteria plan meeting §125"],
   [countWhen (test && x.roster.isSome) omitted.length],
   [countWhen test (omitted.filter (fun s => decide (s.status.years < 3))).length],
   [countWhen test (omitted.filter (·.status.partTimeOrSeasonal)).length],
   [countWhen test (omitted.filter (fun s => !s.status.inPlan && s.status.approvedAgreementBargainedBenefits)).length],
   [countWhen test (omitted.filter (·.status.nonresidentAlienWithNoEmployerUSEarnedIncome)).length],
   [note (test && !p.uniformBenefits) "Preferential benefits fail the benefit test"],
   [note (test && x.relatedByUniformCompensation) "Uniform compensation relation alone is permitted"],
   [note (test && y.keyEmployee416) "Key now or at departure"],
   [note (ok && p.churchExempt) "Church-plan exception to discrimination rules"],
   [note pious "Apply §414(e) plan and employee definitions"],
   [note pious "Use §501(c)(3) organizations"],
   [note (pious && !p.churchExempt) "Employee excluded from the church exception"],
   [note (x.church.any (·.nonreligiousPostsecondary170b1Aii)) "Higher education outside religious training"],
   [note medical "Test for §170(b)(1)(A)(iii) medical organization"],
   [note medical "Include §501(c)(3) exemption on substantially similar medical grounds"],
   [note (test && x.testFormerSeparately) "Separate former employees as regulations require"],
   [note (ok && x.former) "Former employee included"],
   [note (ok && y.paidFrom420e4) "Applicable account cost outside §72(m)(3) contract exception"]]

def lifeReturnRows (x : EmployerTerm) : CreditRows :=
  let priced := lifeReportCents x
  let n := priced.getD 0
  let due := Returns.following ⟨2026,1,31⟩ []
  [[payInCents priced.isSome n, note (n>0) "Report employee name, address and isolated employer cost",
    requireReview priced.isNone "Confirm reportable 2025 term insurance"],
   [clause (n>0 && due.isSome) False (.date (due.getD ⟨2026,1,31⟩)),
    note (n>0) "Furnish cost statement to the employee"]]

inductive GroupTermRules where
  | planTerms (facts : EmployerTerm)
  | annualStatement (facts : EmployerTerm)
  deriving Repr, ToJson, FromJson

def groupTermPlan : GroupTermRules → Plan CreditEffect
  | .planTerms x => ⟨"US:79",termRules x⟩
  | .annualStatement x => ⟨"US:6052",lifeReturnRows x⟩

abbrev insuredEmployeesRule := readPlan groupTermPlan
theorem insuredEmployees_cases (k : String) (x : GroupTermRules) (v : Judgments CreditEffect) :
    resolve (insuredEmployeesRule k) x = some v ↔ permits (insuredEmployeesRule k) x v :=
  prescribed_effect _ _ _

def manualLifeExample : EmployerTerm :=
  {level := {ReceiptsLaw.policy79 85 with
    keyEmployee416 := false,age := 45,coverage := 200000,afterTaxEmployeeCents := 10000},
   qualifiesAndAmountsVerified := true}
def preferredPlan (nonKey : Nat) : EmployerTerm :=
  {level := ReceiptsLaw.policy79 nonKey,qualifiesAndAmountsVerified := true}
def partLife (start : Nat) : EmployerTerm :=
  {level := {manualLifeExample.level with coverage := 40000,fullMonths := 6,afterTaxEmployeeCents := 0},
   firstMonth := start,qualifiesAndAmountsVerified := true}

theorem term_group_and_employer_costs :
    lifeReportCents manualLifeExample = some 17000 ∧
    lifeReportCents (preferredPlan 85) = some 2760 ∧
    lifeReportCents (preferredPlan 84) = some 23000 ∧
    workerTermCost [partLife 1,partLife 1] = some ⟨[0,0],2700,2700⟩ ∧
    workerTermCost [partLife 1,partLife 7] = some ⟨[0,0],0,0⟩ := by decide +kernel

end TaxLaw.BusinessCreditsLaw
