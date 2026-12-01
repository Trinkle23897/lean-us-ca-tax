import TaxLaw.HsaAnnualRule
import TaxLaw.CheckFederalDependence
import TaxLaw.RefundPeriod
import TaxLaw.CheckFederalSenior
import TaxLaw.WageDuty
import TaxLaw.JointFilingAndWageBill
import TaxLaw.JointFederalAndStateFilings
import TaxLaw.FilingDutyByPerson

namespace TaxLaw.FilingAmounts
open TaxCode.Individual (Filing)
open TaxLaw.Returns TaxLaw.CodeConstructionLaw

/-! 2025 Form 1040 Instructions, pp. 9-11. Gross income for these tests
includes amounts excluded by §§121 and 911. Age, dates of death, blindness,
dependent status and the applicable filing status must first be established.
All income amounts below are whole dollars unless marked as cents. -/

def chartARow (f : Filing) (older spouseOlder apart : Bool) : Nat :=
  match f with
  | .single => if older then 17750 else 15750
  | .hoh => if older then 25625 else 23625
  | .mfs => 5
  | .mfj => if apart then 5 else if older && spouseOlder then 34700
      else if older || spouseOlder then 33100 else 31500
  | .qss => if older then 33100 else 31500

-- The $5 footnote tests the individual's income. A joint return in the
-- same household tests the combined amount. A deceased spouse's age
-- counts for a joint return, not for the surviving spouse status.
theorem chart_a_all_rows (f : Filing) (older spouseOlder apart : Bool) :
    adultThreshold f (older.toNat + (f == .mfj && spouseOlder).toNat) apart =
      chartARow f older spouseOlder apart := by
  cases f <;> cases older <;> cases spouseOlder <;> cases apart <;> decide +kernel

-- Chart B caps earned income at $15,300 before adding $450.
def chartBRow (married : Bool) (boxes earned : Nat) : Nat :=
  let extra := boxes * (if married then 1600 else 2000)
  max (1350 + extra) (min earned 15300 + 450 + extra)

theorem dependent_all_rows (married : Bool) (boxes earned : Nat) :
    dependentLimit married boxes earned = chartBRow married boxes earned := by
  cases married <;> simp [dependentLimit, chartBRow] <;> omega

-- The gross test subsumes both standalone income tests. The $5 test is
-- separate and applies only if the spouse files separately AND itemizes.
theorem chart_b_any_split (married separateItemizes : Bool) (boxes earned unearned : Nat) :
    chartB married separateItemizes boxes earned unearned ↔
      (married ∧ separateItemizes ∧ 5 ≤ earned + unearned) ∨
        chartBRow married boxes earned < earned + unearned := by
  cases married <;> cases separateItemizes <;>
    simp [chartB, dependent_all_rows, chartBRow] <;> omega

-- §6012(f) substitutes for (a)(1) in 2018-2025. Use the positive
-- disqualifiers of each exception. Each spouse's filing test is separate.
def obligated (s : IndividualTest) (own spouse : Nat) : Prop :=
  0 < own ∧ (s.married7703 ∨ s.standard63 < own) ∧
    (¬s.jointPermitted ∨ ¬s.homeTogetherAtClose ∨ s.spouseFilesSeparately ∨
     s.eitherDependentUnearnedOverMinimum ∨ s.jointStandard63 < own + spouse)

theorem filing_plan_2025 (q : ReturnFile) (s : IndividualTest) (waived : Bool)
    (individual : q.subject = .individual s waived)
    (beginYear : 20250101 ≤ s.beginDate ∧ s.beginDate ≤ 20251231) :
    claimAt (decidePlan (federalFilingPlan q)) 0 0 =
      some (.enacted (.dutyToFile true)) ↔
    ¬waived ∧ obligated s (s.ownGross + q.addGain121 + q.addIncome911)
      (s.otherGross + q.spouseAdd121and911) := by
  rw [whole_filing_decision]
  have yes : 20171231 < s.beginDate ∧ s.beginDate < 20260101 := by omega
  simp [orderedFiler, subject6012, individual, sectionRequires, within6012f,
    yes.1, yes.2, unshielded, incomeDuty, excused, obligated]
  grind

-- Spouse actually files separately. Below $5 Chart A alone differs
-- from the literal positive-income rule for a §7703 married person.
theorem separate_gap (s : IndividualTest) (m : s.married7703) (f : s.spouseFilesSeparately) :
    incomeDuty s ≠ chartA s.ownGross (chartARow .mfs false false false) ↔
      1 ≤ s.ownGross ∧ s.ownGross ≤ 4 := by
  simp [incomeDuty, excused, chartA, chartARow, m, f]
  grind

theorem joint_wage_entry (x : WageJoint) (v : JointWageBill)
    (ok : wageDutyBill x = some v) :
    (v.federalIncomeRequired6012 ↔ 31500 < x.first + x.second) ∧
    (v.federalFormChartA ↔ 31500 ≤ x.first + x.second) ∧
    (v.californiaIncomeRequired18501 ↔ 36711 < x.first + x.second) := by
  cases h : (Personal.calculate (jointWages x)).toOption <;> simp [wageDutyBill, h] at ok
  subst v
  have hcut : adultThreshold .mfj 0 false = 31500 := rfl
  exact ⟨federal_joint_cutoff x, by simp [chartA, hcut],
    state_wage_cutoff x⟩

-- WagesOnly excludes dependent couples. Other Chart C situations
-- have already been screened before entry, except taxes calculated here.
def jointOther (w : WagesOnly) : Worker := w.jointSpouse.getD ⟨0,false,0,0,0⟩
def earnings (w : WagesOnly) := w.first.wages + (jointOther w).wages
def senior (x : Worker) := decide (65 ≤ x.ageUnderFilingRules)
def instructionLimit (w : WagesOnly) :=
  if w.canClaimFirstAsDependent then
    chartBRow false ((senior w.first).toNat + w.first.blind.toNat) (earnings w)
  else
    chartARow (if w.jointSpouse.isSome then .mfj else .single)
      (senior w.first) (senior (jointOther w)) false

def incomeInstruction (w : WagesOnly) : Prop :=
  instructionLimit w < earnings w ∨
    (¬w.canClaimFirstAsDependent ∧ instructionLimit w = earnings w)

def payerTest (a b limit : Nat) (couple : Bool) :=
  incomeDuty ⟨20250101,a,b,couple,limit,limit,couple,couple,false,false⟩

theorem wage_literal (w : WagesOnly) (limit : Nat) :
    (payerTest w.first.wages (jointOther w).wages limit w.jointSpouse.isSome ||
      (w.jointSpouse.isSome && payerTest (jointOther w).wages w.first.wages limit w.jointSpouse.isSome)) ↔
        limit < earnings w := by
  cases h : w.jointSpouse <;> simp [h, payerTest, incomeDuty, excused, earnings, jointOther]
  all_goals omega

def ageBoxes (w : WagesOnly) :=
  (if w.first.ageUnderFilingRules ≥ 65 then 1 else 0) + (if w.first.blind then 1 else 0)

def wageCutoff (w : WagesOnly) :=
  if w.canClaimFirstAsDependent then dependentLimit false (ageBoxes w) (earnings w)
  else adultThreshold (if w.jointSpouse.isSome then .mfj else .single)
    ((if w.first.ageUnderFilingRules ≥ 65 then 1 else 0) +
      (if (jointOther w).ageUnderFilingRules ≥ 65 then 1 else 0)) false

theorem wage_cutoff (w : WagesOnly) : wageCutoff w = instructionLimit w := by
  have age (x : Worker) : (if x.ageUnderFilingRules ≥ 65 then 1 else 0) = (senior x).toNat := by
    by_cases h : 65 ≤ x.ageUnderFilingRules <;> simp [senior, h]
  have touched (b : Bool) : (if b then 1 else 0) = b.toNat := by cases b <;> rfl
  unfold wageCutoff instructionLimit ageBoxes
  simp only [age, touched, dependent_all_rows]
  split
  · rfl
  · cases h : w.jointSpouse with
    | none => simpa [jointOther, h, senior] using chart_a_all_rows .single (senior w.first) false false
    | some s => simpa [jointOther, h] using chart_a_all_rows .mfj (senior w.first) (senior s) false

theorem duty_review (code guide : Bool) (medicare amt : Int) :
    compareDuty code guide (medicare > 0 || amt > 0) = .review ↔
      medicare ≤ 0 ∧ amt ≤ 0 ∧ guide ≠ code := by
  cases code <;> cases guide <;> simp [compareDuty] <;> grind

theorem wage_report (w : WagesOnly) (r : DutyReturn) (ok : withWages w = .ok r) :
    r.federalLimit = instructionLimit w ∧
    (r.federalInstructions ↔ incomeInstruction w) ∧
    (r.federalLiteral6012f ↔ r.owner.federal.line.standardDeduction.toNat < earnings w) ∧
    (r.federal = .review ↔
      r.owner.federal.line.additionalMedicare ≤ 0 ∧ r.owner.federal.line.amt ≤ 0 ∧
        r.federalInstructions ≠ r.federalLiteral6012f) := by
  unfold withWages at ok
  dsimp only at ok
  split at ok
  · contradiction
  · generalize personal : Personal.calculate _ = p at ok
    cases p with
    | error e => contradiction
    | ok t =>
      injection ok with hr
      subst r
      simp only
      refine ⟨wage_cutoff w, ?_, wage_literal w _, duty_review _ _ _ _⟩
      change (if w.canClaimFirstAsDependent then chartB false false (ageBoxes w) (earnings w) 0
        else chartA (earnings w) (wageCutoff w)) = true ↔ incomeInstruction w
      unfold incomeInstruction
      rw [← wage_cutoff]
      cases h : w.canClaimFirstAsDependent
      · simp [chartA]; omega
      · simp [wageCutoff, h, dependent_all_rows, chart_b_any_split]

-- Spouses and divorce tested at §6013(d)(1)-(2)'s measurement date.
-- No permission from a domestic partnership alone. An active residency
-- election removes only the tested spouse's nonresident bar.
def residentElection (q : FamilyFiling) : Prop :=
  let y := q.taxableYearStart.year
  let g := q.g
  (0 < g.yearElected ∧ g.yearElected ≤ y ∧ g.bothElectedProperly ∧
    g.nraAndCitizenOrResidentSpouseAtThatClose ∧ ¬g.eitherPriorGEnded ∧
    (g.yearElected = y ∨ g.citizenOrResidentDuringMeasuredYear) ∧
    (∀ t ∈ terminations g, y < t)) ∨
  (q.h.nraAtStartResidentAtClose ∧ q.h.marriedToCitizenOrResidentAtClose ∧
    q.h.bothElectedInTimeAndMannerPrescribed ∧ ¬q.h.eitherSpousePreviouslyUsedH)

theorem nra_permission (q : FamilyFiling) :
    ¬nraForJoint q ↔ ¬q.ordinary.status.parties.nraEitherAfterElections ∧
      (¬q.testedSpouseNRAWithoutElection ∨ residentElection q) := by
  have g := mixed_year_iff q.taxableYearStart.year q.g
  simp [madeG] at g
  simp [nraForJoint, residentElection, effectiveH, fullResident]
  grind

def mayFileTogether (q : FamilyFiling) : Prop :=
  let p := q.ordinary.status.parties
  p.spousesAtMeasurement ∧ ¬p.decreeEndingOrSeparating ∧ p.sameBegin ∧
    (¬p.differentEnds ∨ (p.differentDueToDeath ∧ ¬p.survivorRepartneredBeforeClose ∧
      ¬p.shortYear443a1)) ∧ ¬p.nraEitherAfterElections ∧
    (¬q.testedSpouseNRAWithoutElection ∨ residentElection q)

theorem ordinary_joint_permission (q : FamilyFiling) :
    federalPermission (adjustedFamily q).status.parties ↔ mayFileTogether q := by
  rw [federal_joint_criteria]
  simp only [adjustedFamily, nra_permission, mayFileTogether, permittedYear]
  simp
  grind

def authorizedJoint (q : CloseOfYear) : Prop :=
  q.deathOfEither.isNone ∨
    (if q.maker.bothDied || q.maker.decedentAlreadyFiled || q.maker.executorAppointedByLastDayOrAlready
     then q.authorizedRepresentativeMadeReturnForDecedent = true
     else ¬(q.maker.executorAppointedAfterJointReturn ∧ q.maker.separateByExecutorWithinOneYearFromLastDay))

theorem original_joint (q : FamilyFiling) :
    jointMade false (adjustedFamily q) ↔
      q.ordinary.jointInitiallyMade ∧ mayFileTogether q ∧ authorizedJoint q.ordinary := by
  rw [← ordinary_joint_permission]
  simp only [federalPermission, jointMade, disaffirmed, executorOnly, authorizedJoint, adjustedFamily]
  unfold representative
  split <;> simp_all <;> grind

def missingJoint (q : FamilyFiling) : Prop :=
  let m := q.missing
  q.taxableYearStart.valid ∧ m.otherwiseEntitledToFileJoint ∧
    m.missingBecauseOfCombatZoneService112 ∧
    (m.uniformedEntitledToPay37_552 ∨ m.employeeEntitledToPay5_5562) ∧
    (m.designatedVietnamZone ∨
      ∀ d, m.cessationDesignated = some d →
        d.valid ∧ q.taxableYearStart.stamp ≤ (Procedure.months d 24).stamp) ∧
    m.electedByProperJointReturn ∧ ¬m.eitherRevokedByExtendedDueDate ∧ ¬m.disaffirmedUnder6013a3

theorem missing_joint (q : FamilyFiling) : specialJoint q ↔ missingJoint q := by
  cases h : q.missing.cessationDesignated <;>
    simp [specialJoint, missingJoint, mayElectMissing, qualifyingAbsence, revokedMissing, h] <;> grind

def changedJoint (t : SwitchReturns) : Prop :=
  let c := t.election.x
  t.actuallyMadeJoint ∧ c.separateFiledAndJointWasPermissible ∧ c.filingPeriodExpired ∧
    recordedSwitch t ∧
    (∃ d, following (Procedure.months c.originalDue 36) t.closedAtFilingPlace = some d ∧
      c.requested.stamp ≤ d.stamp) ∧
    ¬(c.deficiencyNotice ∧ c.timelyTaxCourtPetitionOrCAProtestOrAppeal) ∧
    ¬c.recoverySuitStarted ∧ ¬c.closingAgreement ∧ ¬c.usCompromise7122 ∧
    (c.deceased → c.executorOrAdministratorSigned)

theorem joint_conversion (t : SwitchReturns) : switched false t ↔ changedJoint t := by
  cases day : following (Procedure.months t.election.x.originalDue 36) t.closedAtFilingPlace <;>
    simp [switched, exact_switch_bar, changedJoint, withinSwitch, electionDeadline, anniversary, day]
  grind

theorem actual_switch (q : FamilyFiling) :
    switched false (checkedSwitch q) ↔
      (mayFileTogether q ∨ missingJoint q) ∧ ∃ t, q.fromSeparate = some t ∧ changedJoint t := by
  rw [joint_conversion, ← ordinary_joint_permission, ← missing_joint]
  cases h : q.fromSeparate <;>
    simp [changedJoint, checkedSwitch, h, effectiveInitialMarriage, recordedSwitch] <;> grind

-- §6013(d)(3) posts the combined amount and joint-and-several liability
-- only on a joint return that was actually made. Checking permission alone
-- does not establish an election. §6015 relief is a separate inquiry.
theorem joint_income_entry (q : FamilyFiling) :
    claimAt (decidePlan (jointStatute (.federalFamily q))) 28 0 =
      some (.enacted (.recalculatedTotalIncome (q.ordinary.firstIncome + q.ordinary.secondIncome) true)) ↔
    missingJoint q ∨ (mayFileTogether q ∧
      ((q.ordinary.jointInitiallyMade ∧ authorizedJoint q.ordinary) ∨
        ∃ t, q.fromSeparate = some t ∧ changedJoint t)) := by
  rw [joint_amount_in_6013d]
  simp only [federalFiled, Bool.or_eq_true, original_joint, actual_switch, missing_joint]
  grind

-- Collect Chart C facts *after* applying the substantive coverage,
-- treaty, minister, account, Marketplace and transaction rules.
-- Item 1 includes all special taxes owed. Under the applicable
-- instructions a separate Form 5329 or Schedule H can suffice.
-- This screen flags a filing ground, not a choice of form.
structure Activities where
  healthAccountDistribution : Bool := false
  netSelfEmployment30k : Int := 0
  coveredChurchWagesCents : Nat := 0
  deriving Repr, Lean.ToJson, Lean.FromJson

structure OtherGrounds where
  me : Activities := {}
  jointSpouse : Option Activities := none
  specialTaxesOwedCents : Nat := 0
  marketplaceAdvanceForSelfSpouseOrDependent : Bool := false
  inclusion965 : Bool := false
  installments965h : Bool := false
  deferred965i : Bool := false
  purchaseReducedByDealerTransfer : Bool := false
  deriving Repr, Lean.ToJson, Lean.FromJson

def additionalGround (a : Activities) :=
  a.healthAccountDistribution || SE.fileSE false a.netSelfEmployment30k ||
    a.coveredChurchWagesCents ≥ 10828

def chartC (g : OtherGrounds) :=
  additionalGround g.me || g.jointSpouse.any additionalGround || g.specialTaxesOwedCents > 0 ||
    g.marketplaceAdvanceForSelfSpouseOrDependent || g.inclusion965 || g.installments965h ||
    g.deferred965i || g.purchaseReducedByDealerTransfer

-- In each of items 2-4, test each person individually. 30,000 units
-- per dollar retain the precision of the project's Schedule SE formulas.
theorem chart_c_seven (g : OtherGrounds) :
    let family := g.me :: g.jointSpouse.toList
    chartC g ↔ 0 < g.specialTaxesOwedCents ∨
      (∃ a ∈ family, a.healthAccountDistribution) ∨
      (∃ a ∈ family, 12000000 ≤ a.netSelfEmployment30k) ∨
      (∃ a ∈ family, 10828 ≤ a.coveredChurchWagesCents) ∨
      g.marketplaceAdvanceForSelfSpouseOrDependent ∨
      (g.inclusion965 ∨ g.installments965h ∨ g.deferred965i) ∨
      g.purchaseReducedByDealerTransfer := by
  cases h : g.jointSpouse <;>
    simp [chartC, additionalGround, SE.fileSE, h] <;> grind

-- Rounding each person's actual church wages to whole dollars before
-- testing $108.28 would destroy this distinction.
theorem chart_c_separate_bases :
    chartC {
      me := {netSelfEmployment30k := 300*30000}
      jointSpouse := some {netSelfEmployment30k := 300*30000}} = false ∧
    chartC {jointSpouse := some {netSelfEmployment30k := 400*30000}} = true ∧
    chartC {me := {coveredChurchWagesCents := 10827}} = false ∧
    chartC {me := {coveredChurchWagesCents := 10828}} = true := by decide +kernel

-- Applications of the normal Personal.calculate entry, with no
-- income but wages, no dependents of the taxpayer, and no Chart C facts.
def filingOutcome (amount age : Nat) (blind dependent : Bool) :=
  let w : WagesOnly := ⟨⟨age, blind, amount, 0, 0⟩, none, dependent, true, false⟩
  (withWages w).toOption.map (fun result =>
    (result.owner.federal.line.standardDeduction, result.federalLimit, result.federal))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem blind_and_dependent :
    filingOutcome 15750 23 false false = some (15750, 15750, .review) ∧
    filingOutcome 17000 23 true false = some (17750, 15750, .review) ∧
    filingOutcome 17000 23 true true = some (17750, 17750, .noIdentifiedDuty) ∧
    filingOutcome 17751 23 true true = some (17750, 17750, .required) := by decide +kernel

-- Age-related additional standard deduction belongs in the cutoff.
-- The separate §151(d)(5)(C) enhanced senior deduction does not.
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem senior_threshold :
    filingOutcome 17750 65 false false = some (17750, 17750, .review) ∧
    filingOutcome 17751 65 false false = some (17750, 17750, .required) := by decide +kernel

-- Aged on the day before turning 65. If the return is for a decedent,
-- use the death date. The surviving spouse can attain 65 later that year.
open TaxLaw.CheckFederalSenior (Adult aged)

theorem reached_65 (a : Adult) :
    aged a ⟨2025,12,31⟩ ↔ a.birthday65.stamp ≤ 20260101 := by
  have last : (California.Statute.tomorrow ⟨2025,12,31⟩).stamp = 20260101 := by decide +kernel
  simp [aged, last]

-- For §63(c), a person's loss of sight increases the standard deduction.
-- For Chart A, only age increases the threshold. Single, head, QSS
-- and cohabiting married couples are within the following branch.
open TaxCode.Individual (Household Person)

def spousePerson (h : Household) : Person := h.spouse.getD {age := 0}

def nondependentA (h : Household) :=
  chartARow h.filing (h.head.age ≥ 65) ((spousePerson h).age ≥ 65) false

def blindAddition (h : Household) : Nat :=
  match h.filing with
  | .single | .hoh => if h.head.blind then 2000 else 0
  | .qss => if h.head.blind then 1600 else 0
  | .mfj => 1600 * (h.head.blind.toNat + (spousePerson h).blind.toNat)
  | .mfs => 0

open TaxCode.Individual in
theorem standard_over_chart (h : Household) (b : B.Facts) (earned : Nat)
    (notDependent : h.canBeClaimedAsDependent = false) (f : h.filing ≠ .mfs) :
    Standard.standard h b false earned = (nondependentA h + blindAddition h : Nat) := by
  cases s : h.spouse <;> cases k : h.filing <;>
    simp [Standard.standard, Standard.basic, notDependent, B.basicStandard, B.basicOther,
      B.additionalStandard, B.additionalUnit, B.additionalCount, B.personBoxes,
      nondependentA, blindAddition, spousePerson, chartARow, Bool.toNat, k, s] at * <;> grind

-- Connect the independently entered Chart A to the cell actually
-- printed by Personal.calculate, even when the taxpayer itemizes.
-- In this path the disaster amount is tracked separately.
open TaxCode.Individual in
theorem personal_standard (x : Personal.Input) (r : Personal.Output)
    (ok : Personal.calculate x = .ok r) :
    ∃ p, Personal.prepare x = .ok p ∧
      (let h := withScheduleCQbi p.h
       h.filing ≠ .mfs → h.canBeClaimedAsDependent = false → p.state.spouseDependent = false →
         r.federal.line.standardDeduction.toNat = nondependentA h + blindAddition h) := by
  obtain ⟨p, i, prepared, rfl⟩ := Personal.charged_return x r ok
  refine ⟨p, prepared, ?_⟩
  intro h f me spouse
  have z : Definitions.spouseExtra h.filing i x.elections.separateSpouse? = 0 := by
    cases x.elections.separateSpouse? <;> simp [Definitions.spouseExtra, f]
  change (Standard.standard h _ p.state.spouseDependent p.state.items.dependentExtraEarned +
       Definitions.spouseExtra h.filing i x.elections.separateSpouse?).toNat = _
  rw [z, Int.add_zero, spouse, standard_over_chart h _ _ me f]
  rfl

-- Positive standard deduction T. The exact conflict range is closed
-- at both ends. Extra can include blindness or a qualified disaster loss.
theorem closed_conflict_range (ordinary extra gross : Nat) :
    chartA gross ordinary ≠ decide (ordinary + extra < gross) ↔
      ordinary ≤ gross ∧ gross ≤ ordinary + extra := by
  simp [chartA]
  grind

-- The comparison under §6013(b)(3)(A) for one earlier separate
-- filing counts age under §63(f)(1)(A), not blindness or the enhanced
-- senior deduction. Use the filing date floor applicable to that return.
theorem assessment_on_conversion (x : SwitchReturns) :
    assessmentDay false x =
      if x.bothFiledSeparately ∨ (x.nonfiler65OrOlder ∧ x.nonfilerGross < 1600) then
        max x.lastSeparate.stamp x.separateReturnMinimumDate.stamp
      else x.election.x.requested.stamp := by
  cases h : x.nonfiler65OrOlder <;>
    simp [assessmentDay, assessmentFiling, datedSwitch, comparison2025, h,
      TaxCode.Individual.B.additionalUnit, Nat.max_comm]

def assessmentRow (x : SwitchReturns) : Nat :=
  if x.bothFiledSeparately then 11 else if x.nonfiler65OrOlder && x.nonfilerGross < 1600 then 12 else 13

-- Read the adopted assessment date in the actual §6013 plan.
theorem actual_assessment_date (q : FamilyFiling) (changed : switched false (checkedSwitch q)) :
    let t := checkedSwitch q
    claimAt (decidePlan (jointStatute (.federalFamily q))) (assessmentRow t) 0 =
      some (.enacted (.designatedDate "Assessment, collection and delinquency"
        (if t.bothFiledSeparately ∨ (t.nonfiler65OrOlder ∧ t.nonfilerGross < 1600)
         then max t.lastSeparate.stamp t.separateReturnMinimumDate.stamp
         else t.election.x.requested.stamp))) := by
  intro t
  rw [← assessment_on_conversion, every_effect_iff]
  let effect := JointEffect.designatedDate "Assessment, collection and delinquency" (assessmentDay false t)
  have c : switched false t := changed
  have low : decide (t.nonfilerGross < comparison2025 t) =
      (t.nonfiler65OrOlder && t.nonfilerGross < 1600) := by
    cases b : t.nonfiler65OrOlder <;> simp [comparison2025, b, TaxCode.Individual.B.additionalUnit]
  unfold assessmentRow
  split
  · refine ⟨clause (switched false t ∧ t.bothFiledSeparately) False effect, rfl, ?_⟩
    simp_all [clause, effect]
  · split
    · refine ⟨clause (switched false t ∧ ¬t.bothFiledSeparately ∧
        decide (t.nonfilerGross < comparison2025 t)) False effect, rfl, ?_⟩
      simp_all [clause, effect]
    · refine ⟨clause (switched false t ∧ ¬t.bothFiledSeparately ∧
        ¬decide (t.nonfilerGross < comparison2025 t)) False effect, rfl, ?_⟩
      simp_all [clause, effect]

theorem actual_payment_credit (q : FamilyFiling) :
    let t := checkedSwitch q
    claimAt (decidePlan (jointStatute (.federalFamily q))) 4 2 =
      some (.enacted (.carriedPaymentCents
        ((t.election.paymentsAndCredits : Int) - t.election.refundsAndRepayments))) ↔
      (mayFileTogether q ∨ missingJoint q) ∧ ∃ x, q.fromSeparate = some x ∧ changedJoint x := by
  intro t
  rw [← actual_switch, every_effect_iff]
  change (∃ s, some (clause (switched false t) False
      (JointEffect.carriedPaymentCents (carryPayment t.election))) = some s ∧
      s.condition ∧ ¬s.exception ∧ s.effect = _) ↔ switched false t
  simp [clause, carryPayment]

-- 26 CFR §1.6013-2(c)(1) describes a distinct test for one prior
-- return. When that prior return itself was voluntary, (ii)-(iii)
-- do not supply the missing case. Use none instead of extrapolating.
def regulationAssessment (x : SwitchReturns) (firstRequired secondRequired : Bool) : Option Nat :=
  if x.bothFiledSeparately || (firstRequired && !secondRequired) then
    some (max x.lastSeparate.stamp x.separateReturnMinimumDate.stamp)
  else if firstRequired && secondRequired then some x.election.x.requested.stamp
  else none

theorem assessment_date_disagrees (x : SwitchReturns) (otherRequired : Bool) :
    some (assessmentDay false x) ≠ regulationAssessment x true otherRequired ↔
      ¬x.bothFiledSeparately ∧
      max x.lastSeparate.stamp x.separateReturnMinimumDate.stamp ≠ x.election.x.requested.stamp ∧
      (otherRequired ↔ x.nonfiler65OrOlder ∧ x.nonfilerGross < 1600) := by
  rw [assessment_on_conversion]
  unfold regulationAssessment
  cases otherRequired <;> simp <;> grind

-- A couple in a separate-property state lived apart at year end.
-- Both are 23, never blind, no dependents, and no Chart C duties.
-- One has $15,000 of wages and files separately by April 15. The
-- other has no income. Neither return has a positive income tax.
def nonfilerChange (older : Bool) (gross : Nat) : SwitchReturns :=
  let x := switchedOn ⟨2026,5,20⟩
  {x with
    election := {x.election with paymentsAndCredits := 0, refundsAndRepayments := 0,
                                 otherwiseIrrevocableIncomeCreditDeductionElection := false}
    amountsCents := ⟨0,0,false,false⟩
    nonfiler65OrOlder := older
    nonfilerGross := gross
    nonfilerAGI := gross}

def apartIncome (first : Bool) : IndividualTest :=
  ⟨20250101, (if first then 15000 else 0), (if first then 0 else 15000),
   true, 15750, 31500, true, false, !first, false⟩

theorem zero_and_senior_nonfiler :
    let t := nonfilerChange false 0
    incomeDuty (apartIncome true) ∧ ¬incomeDuty (apartIncome false) ∧
    switched false t ∧ assessmentDay false t = 20260520 ∧
      regulationAssessment t (incomeDuty (apartIncome true)) (incomeDuty (apartIncome false)) =
        some 20260415 ∧
      t.election.x.originalDue.stamp = 20260415 ∧ includeThrough (datedSwitch t) = 20270520 ∧
      assessmentDay false (nonfilerChange true 1599) = 20260415 ∧
      assessmentDay false (nonfilerChange true 1600) = 20260520 := by decide +kernel

open California (Date)
open TaxLaw.Remedy (refundLimit)

-- IRM 25.6.1.9.4.4(8), addressing the assessment statute.
-- The text says $5 for 2018-2025. It gives no separate rule for age.
def manualAssessment (x : SwitchReturns) :=
  let day := if x.bothFiledSeparately || x.nonfilerGross < 5 then x.lastSeparate
    else x.election.x.requested
  max day.stamp x.separateReturnMinimumDate.stamp

theorem manual_assessment_difference (x : SwitchReturns)
    (expired : x.separateReturnMinimumDate.stamp ≤ x.election.x.requested.stamp) :
    assessmentDay false x ≠ manualAssessment x ↔
      ¬x.bothFiledSeparately ∧
      max x.lastSeparate.stamp x.separateReturnMinimumDate.stamp ≠ x.election.x.requested.stamp ∧
      ((¬x.nonfiler65OrOlder ∧ x.nonfilerGross < 5) ∨
        (x.nonfiler65OrOlder ∧ 5 ≤ x.nonfilerGross ∧ x.nonfilerGross < 1600)) := by
  rw [assessment_on_conversion]
  simp [manualAssessment]
  grind

theorem manual_four_and_five :
    manualAssessment (nonfilerChange false 0) = 20260415 ∧
    manualAssessment (nonfilerChange false 4) = 20260415 ∧
    manualAssessment (nonfilerChange false 5) = 20260520 ∧
    manualAssessment (nonfilerChange true 5) = 20260520 ∧
    assessmentDay false (nonfilerChange true 5) = 20260415 := by decide +kernel

-- §6013(b)(3)(B) and 26 CFR §1.6013-2(c)(2) use the same date
-- for §6511, independently of gross income, age and extension status.
-- The day labeled "Refund claim deemed filing date" is the date of
-- the joint tax return for §6511. A later independent claim has its own date.
theorem actual_refund_date (q : FamilyFiling) :
    let t := checkedSwitch q
    claimAt (decidePlan (jointStatute (.federalFamily q))) 15 0 =
      some (.enacted (.designatedDate "Refund claim deemed filing date" t.election.x.originalDue.stamp)) ↔
      (mayFileTogether q ∨ missingJoint q) ∧ ∃ x, q.fromSeparate = some x ∧ changedJoint x := by
  intro t
  rw [← actual_switch, every_effect_iff]
  change (∃ s, some (clause (switched false t) False (JointEffect.designatedDate
      "Refund claim deemed filing date" t.election.x.originalDue.stamp)) = some s ∧
      s.condition ∧ ¬s.exception ∧ s.effect = _) ↔ switched false t
  simp [clause]

-- W-2-only payments of calendar-year individuals. The initial separate
-- return was timely. Use if only ordinary deadlines apply, same place of
-- performance, no extension, disability, postponement, competing claim,
-- agreement, payments after the original due date, or court proceeding.
-- First establish the legally filed claim day including any §7502 rule.
def due2025 : Date := ⟨2026,4,15⟩

def withheldClaim (day : Date) (retained tax carry : Nat) : Remedy.Claims :=
  ⟨due2025, some due2025, day, 0, [⟨.wageWithholding, ⟨2025,12,31⟩, retained⟩], tax, carry⟩

-- §7503 / Rev. Rul. 66-118 / IRM 25.6.1.10.3.3.2.1(3)(c).
-- For a timely filing after the nominal last day also use that
-- nominal day for the lookback. Keep the actual conversion date.
def refundClaimDay (x : SwitchReturns) (day : Date) : Option Date := do
  guard (day.valid && x.election.x.requested.stamp ≤ day.stamp)
  let opened ← electionDeadline false x
  let last := anniversary false x
  return if last.stamp < day.stamp && day.stamp ≤ opened.stamp then last else day

-- Amounts on the election are cents. Use whole-dollar payments and
-- liabilities, as required by Remedy.Claims. The carry is in dollars.
-- 26 CFR §301.6402-3(a)(5). Use the date assigned to the new joint
-- return for the full overpayment disclosed and requested on that return, unless
-- §7502 supplies a postmark date. A later independent request has its
-- own filing date. Remittances here consist exclusively of withholding.
inductive ClaimSource where
  | disclosedOnJointReturn
  | datedClaim (filed : Date)
  deriving Repr, Lean.ToJson, Lean.FromJson

def switchedRefund (q : FamilyFiling) (source : ClaimSource) (carry : Nat) : Option Remedy.Window := do
  let t := checkedSwitch q
  let paid := carryPayment t.election
  let tax := t.amountsCents.joint
  guard (switched false t && t.election.x.originalDue == due2025 && 0 ≤ paid &&
    paid % 100 == 0 && tax % 100 == 0)
  let day ← match source with
    | .disclosedOnJointReturn => some due2025
    | .datedClaim filed => refundClaimDay t filed
  return refundLimit (withheldClaim day (paid.toNat / 100) (tax / 100) carry)

def withheldOnConversion (q : FamilyFiling) (claimDay : Date) (carry : Nat) :=
  switchedRefund q (.datedClaim claimDay) carry

set_option maxRecDepth 50000 in
theorem timely_lookback (d : Date) (valid : d.valid)
    (start : 20260415 ≤ d.stamp) (finish : d.stamp ≤ 20290415) :
    (Remedy.back d 36).stamp ≤ 20260415 := by
  have fields : 1 ≤ d.month ∧ d.month ≤ 12 ∧ 1 ≤ d.day ∧ d.day ≤ 31 := by
    simp [Date.valid] at valid
    grind
  have range : 2026 ≤ d.year ∧ d.year ≤ 2029 := by
    simp only [Date.stamp] at start finish
    omega
  have adjust : ISO.afterMonths {d with year := d.year - 3} 0 =
      {d with year := d.year - 3} := by
    simp [ISO.afterMonths]
    omega
  change (Procedure.months {d with year := d.year - 3} 0).stamp ≤ _
  simp only [Procedure.months, adjust]
  have april (h : d.year = 2029) (h' : d.month = 4) :
      ({d with year := d.year - 3} : Date).valid := by
    simp [Date.valid, h, h']
    simp [Date.stamp, h, h'] at finish
    omega
  simp only [Date.stamp] at finish
  split
  · simp only [Date.stamp]
    omega
  · simp only [Date.stamp]
    grind

theorem refund_from_withholding (d : Date) (valid : d.valid)
    (start : 20260415 ≤ d.stamp) (retained tax carry : Nat) :
    (refundLimit (withheldClaim d retained tax carry)).maximumBeforeOffsets =
      if d.stamp ≤ 20290415 then retained - tax - carry else 0 := by
  let c := withheldClaim d retained tax carry
  have year : due2025.stamp = 20260415 := rfl
  have stop : (Procedure.months (Remedy.laterDate due2025 due2025) 36).stamp = 20290415 := by decide +kernel
  have paid (mode : Bool) : Remedy.paidOn mode c ⟨.wageWithholding, ⟨2025,12,31⟩, retained⟩ =
      due2025 := rfl
  have cutoff : Remedy.withinThree c = decide (d.stamp ≤ 20290415) := by
    simp [Remedy.withinThree, Remedy.threeEnd, c, withheldClaim, year, stop, start]
  change (refundLimit c).maximumBeforeOffsets = _
  simp only [refundLimit, cutoff]
  by_cases inTime : d.stamp ≤ 20290415
  · have back := timely_lookback d valid start inTime
    have claim : c.claimOrAgencyAllowance = d := rfl
    have ext : c.ordinaryExtensionMonths = 0 := rfl
    have deposits : c.deposits = [⟨.wageWithholding, ⟨2025,12,31⟩, retained⟩] := rfl
    simp [inTime, Remedy.limited, claim, ext, deposits, List.filter, paid, year, back, start]
    simp [c, withheldClaim, Remedy.leftOver]
    omega
  · have prior : Remedy.withinTwo c = false := by
      have deposits : c.deposits = [⟨.wageWithholding, ⟨2025,12,31⟩, retained⟩] := rfl
      have claim : c.claimOrAgencyAllowance = d := rfl
      have two : (Procedure.months due2025 24).stamp = 20280415 := by decide +kernel
      simp [Remedy.withinTwo, deposits, claim, paid, year, two, start]
      omega
    simp [inTime, Remedy.limited, prior]

theorem disclosed_refund_amount (q : FamilyFiling) (carry : Nat) (w : Remedy.Window)
    (ok : switchedRefund q .disclosedOnJointReturn carry = some w) :
    let t := checkedSwitch q
    w.maximumBeforeOffsets =
      (carryPayment t.election).toNat / 100 - t.amountsCents.joint / 100 - carry := by
  intro t
  simp [switchedRefund, guard, Option.bind_eq_some_iff] at ok
  obtain ⟨_, rfl⟩ := ok
  have valid : due2025.valid := by decide +kernel
  have day : due2025.stamp = 20260415 := rfl
  rw [refund_from_withholding _ valid (by omega)]
  simp [day, t]

-- Put the last authorized workday back into the formula, so that
-- both the reported refund and its range refer to actual claim dates.
theorem converted_withholding (q : FamilyFiling) (day opened : Date) (carry : Nat)
    (w : Remedy.Window) (ok : withheldOnConversion q day carry = some w)
    (openedAt : electionDeadline false (checkedSwitch q) = some opened) :
    let t := checkedSwitch q
    let net := (carryPayment t.election).toNat / 100 - t.amountsCents.joint / 100 - carry
    w.maximumBeforeOffsets = if day.stamp ≤ max opened.stamp 20290415 then net else 0 := by
  intro t net
  change electionDeadline false t = some opened at openedAt
  unfold withheldOnConversion switchedRefund refundClaimDay at ok
  dsimp only at ok
  simp only [← show t = checkedSwitch q from rfl, openedAt] at ok
  simp [guard, Option.bind_eq_some_iff] at ok
  obtain ⟨⟨converted, due, _⟩, a, ⟨⟨valid, filed⟩, adjustment⟩, rfl⟩ := ok
  have anniversary2029 : anniversary false t = ⟨2029,4,15⟩ := by
    unfold anniversary
    rw [due]
    decide +kernel
  have start : 20260415 ≤ day.stamp := by
    have h := (joint_conversion t).mp converted
    have recorded := h.2.2.2.1
    simp [recordedSwitch, due] at recorded
    have d : due2025.stamp = 20260415 := rfl
    grind
  rw [anniversary2029] at adjustment
  change (if 20290415 < day.stamp ∧ day.stamp ≤ opened.stamp then ⟨2029,4,15⟩ else day) = a at adjustment
  split at adjustment
  · subst a
    rw [refund_from_withholding _ (by decide +kernel) (by decide +kernel)]
    have y : (Date.mk 2029 4 15).stamp = 20290415 := rfl
    rw [y]
    simp [net]
    omega
  · subst a
    rw [refund_from_withholding _ valid start]
    dsimp only [net]
    grind

-- Separate-property state, lawfully married citizens both age 23, apart
-- at year end, no dependents, itemization, credits or other taxes.
-- 2025 Tax Table p. 69: $9,250 taxable at MFS, $0 taxable jointly.
def wageChange (day : Date) : FamilyFiling :=
  let q := lateFamily false
  let t := nonfilerChange false 0
  let first := (TaxCode.Individual.C.regularTax .mfs (25000-15750) 0).toNat
  let both := (TaxCode.Individual.C.regularTax .mfj (max (25000-31500) 0) 0).toNat
  let updated := {t.election with
    paymentsAndCredits := 92800
    x := {t.election.x with requested := day}}
  {q with
    ordinary := {q.ordinary with firstIncome := 25000, secondIncome := 0}
    fromSeparate := some {t with election := updated, amountsCents := ⟨100*first,100*both,false,false⟩}}

set_option maxRecDepth 50000 in
theorem holiday_recovery :
    let q := wageChange ⟨2029,4,17⟩
    let t := checkedSwitch q
    federalFiled q ∧ t.amountsCents.priorTotal = 92800 ∧ t.amountsCents.joint = 0 ∧
    assessmentDay false t = 20290417 ∧ regulationAssessment t true false = some 20260415 ∧
    (switchedRefund q .disclosedOnJointReturn 0).map (·.maximumBeforeOffsets) = some 928 ∧
    (withheldOnConversion q ⟨2029,4,17⟩ 0).map (·.maximumBeforeOffsets) = some 928 ∧
    withheldOnConversion (wageChange ⟨2029,4,18⟩) ⟨2029,4,18⟩ 0 = none ∧
    (refundLimit (withheldClaim ⟨2029,4,17⟩ 928 0 0)).maximumBeforeOffsets = 0 := by
  decide +kernel

-- A valid conversion already occurred. This independent later claim
-- concerns an overpayment undisclosed at conversion and never previously
-- claimed. It has $928 withheld and a $250 ordinary payment. No disability,
-- weekend or special period applies at the two-year cutoff.
theorem later_claim_recent_payment :
    let initial := withheldClaim ⟨2029,5,21⟩ 928 0 0
    let v := refundLimit {initial with
      deposits := ⟨.ordinary,⟨2028,2,1⟩,250⟩ :: initial.deposits}
    v.withinReturnPeriod = false ∧ v.timely ∧ v.overpaidAfterNextYear = 1178 ∧
      v.maximumBeforeOffsets = 250 ∧
    (refundLimit initial).maximumBeforeOffsets = 0 ∧
    (refundLimit (withheldClaim due2025 928 0 0)).maximumBeforeOffsets = 928 := by decide +kernel

-- §151(d)(5)(B) preserves entitlement to claim a §152 qualifying
-- relative. Treas. Reg. §1.152-2(e)(1), RP 2024-40 §2.24: $5,200
-- in 2025. Contrast the *dollar* comparison in §6013(b)(3)(A).
open CheckFederalDependence (Family)
def supportedMother (interest : Nat) : Family :=
  {CheckFederalDependence.family with
    subject := {CheckFederalDependence.youth with
      born := ⟨1952,4,2⟩
      ordinaryGrossCents := 100*interest}
    home := {CheckFederalDependence.parentHouse with linkToEither := .parent}}

theorem parent_qualification (interest : Nat) :
    CheckFederalDependence.run (supportedMother interest) =
      .ordinary (if interest < 5200 then .relative else .notDependent) := by
  change (if (decide (100 * interest < 520000) && true) then
    StatutoryCheck.Outcome.ordinary CheckFederalDependence.Status.relative
    else .ordinary .notDependent) = _
  by_cases h : interest < 5200 <;> simp [h] <;> omega

-- Both spouses live in the same home and neither filed jointly.
-- The elderly parent keeps her interest, spends none on support,
-- and receives all support from a nondependent adult child.
-- Her spouse has no income and has made no separate return.
-- There is no Chart C duty or refund-only joint election.
def parentsFiling (interest jointStandard : Nat) : Option (Bool × Bool) :=
  match CheckFederalDependence.run (supportedMother interest) with
  | .ordinary .relative =>
    let s : IndividualTest :=
      ⟨20250101,interest,0,true,2950,jointStandard,true,true,false,interest > 1350⟩
    some (incomeDuty s, chartB true false 1 0 interest)
  | _ => none

-- For the §6012(f)(2)(D) condition the $1,350 itself receives no
-- age increase. In Chart B the older married dependent receives $1,600.
set_option maxRecDepth 50000 in
theorem aged_dependent (interest jointStandard : Nat)
    (relative : interest < 5200) (joint : 1350 ≤ jointStandard) :
    parentsFiling interest jointStandard =
      some (decide (1350 < interest), decide (2950 < interest)) := by
  unfold parentsFiling
  rw [parent_qualification, ite_eq_left relative]
  simp [incomeDuty, excused, chartB, dependentLimit]
  grind

theorem dependent_interest :
    parentsFiling 1350 2950 = some (false, false) ∧
    parentsFiling 1351 2950 = some (true, false) ∧
    parentsFiling 1351 33100 = some (true, false) ∧
    CheckFederalDependence.run (supportedMother 5199) = .ordinary .relative ∧
    CheckFederalDependence.run (supportedMother 5200) = .ordinary .notDependent := by
  decide +kernel

-- 1040 Chart C, item 2. Use gross amounts paid out before rounding or
-- applying the medical and rollover exclusions. The spouse is considered
-- only on a joint return. Preserve independently established grounds.
def addMedicalReceipts (g : OtherGrounds) (own spouse : Nat) : OtherGrounds :=
  let add (n : Nat) (a : Activities) :=
    {a with healthAccountDistribution := a.healthAccountDistribution || n > 0}
  {g with me := add own g.me, jointSpouse := g.jointSpouse.map (add spouse)}

theorem chart_c_receipts (g : OtherGrounds) (own spouse : Nat) :
    chartC (addMedicalReceipts g own spouse) ↔
      chartC g ∨ 0 < own ∨ (g.jointSpouse.isSome ∧ 0 < spouse) := by
  cases h : g.jointSpouse <;>
    simp [chartC, additionalGround, addMedicalReceipts, h] <;> grind

open IncomeDeductionsLaw (AccountHolder HealthBill accountOutflow excludedRollover
  usedMedically holderInput hsaTaxes ordinaryInclusion noPenalty)

-- The personal calculator stores line 14c. Only the raw account
-- record retains the indirect rollover included on both 14a and 14b.
theorem personal_hsa_lines (r : AccountHolder) (x : Personal.Input)
    (entered : holderInput r = some x) :
    let p := r.savings.payment
    ∃ a : HSA.Account, x.hsa = some a ∧
      accountOutflow p 0 = a.distribution + excludedRollover p ∧
      a.distribution = usedMedically p + ordinaryInclusion p 0 ∧
      (HSA.compute x.base.household.head.age a).includedDistributions =
        accountOutflow p 0 - excludedRollover p - usedMedically p ∧
      (HSA.compute x.base.household.head.age a).additionalTax =
        if noPenalty p then 0 else (ordinaryInclusion p 0 + 2) / 5 := by
  intro p
  simp [holderInput, guard, Option.bind_eq_some_iff] at entered
  obtain ⟨valid, rfl⟩ := entered
  have principal : p.correctionPrincipal = 0 := by unfold p; grind
  have splitPayment := (IncomeDeductionsLaw.all_outflow_accounted_for p 0).1
  simp [IncomeDeductionsLaw.correctedPrincipal, IncomeDeductionsLaw.separateIncome,
    IncomeDeductionsLaw.corrected, principal] at splitPayment
  refine ⟨_, rfl, ?_, rfl, ?_⟩
  · change accountOutflow p 0 = usedMedically p + ordinaryInclusion p 0 + excludedRollover p
    omega
  change usedMedically p + ordinaryInclusion p 0 - usedMedically p = _ ∧
    (usedMedically p + ordinaryInclusion p 0 - usedMedically p -
      (if noPenalty p then ordinaryInclusion p 0 else 0) + 2) / 5 = _
  split <;> omega

-- One ordinary account, with no testing-period income reportable
-- for 2025, death, deemed distribution, or separate corrective payment.
-- Contributions here are for 2025. A same-owner trustee transfer never
-- passed through the beneficiary and is in neither input amount.
structure HealthFiling where
  bill : HealthBill
  gross14a : Nat
  excluded14b : Nat
  expenses15 : Nat
  attach8889 : Bool
  chartCRequired : Bool
  deriving DecidableEq, Repr, Lean.ToJson

def healthFiling (r : AccountHolder) (g : OtherGrounds := {}) : Option HealthFiling := do
  let bill ← hsaTaxes r
  let p := r.savings.payment
  let c := r.savings.contribution
  let gross := accountOutflow p 0
  return ⟨bill, gross, excludedRollover p, usedMedically p,
    gross + c.paidForYear + c.employer106d > 0, chartC (addMedicalReceipts g gross 0)⟩

theorem filing_by_hsa_activity (r : AccountHolder) (g : OtherGrounds) (v : HealthFiling)
    (ok : healthFiling r g = some v) :
    let p := r.savings.payment
    let c := r.savings.contribution
    hsaTaxes r = some v.bill ∧
    (v.attach8889 ↔ 0 < accountOutflow p 0 ∨ 0 < c.paidForYear ∨ 0 < c.employer106d) ∧
    (v.chartCRequired ↔ chartC g ∨ 0 < usedMedically p ∨
      0 < ordinaryInclusion p 0 ∨ 0 < excludedRollover p) := by
  intro p c
  unfold healthFiling at ok
  simp [Option.bind_eq_some_iff] at ok
  obtain ⟨b, entered, rfl⟩ := ok
  refine ⟨entered, ?_, ?_⟩
  · change (decide (accountOutflow p 0 + c.paidForYear + c.employer106d > 0) = true) ↔ _
    simp
    omega
  · change chartC (addMedicalReceipts g (accountOutflow p 0) 0) ↔ _
    rw [chart_c_receipts]
    simp [hsaTaxes, Option.bind_eq_some_iff] at entered
    obtain ⟨x, hx, _⟩ := entered
    obtain ⟨_, _, total, included, _⟩ := personal_hsa_lines r x hx
    grind

-- Reconcile the outgoing payments. "Sent" counts beneficiary
-- distributions and documented direct HSA transfers, excluding fees,
-- trades and internal cash movements. An indirect rollover belongs
-- to the beneficiary portion, even when the personal input is zero.
theorem reconcile_hsa_payments (r : AccountHolder) (g : OtherGrounds) (v : HealthFiling)
    (sent direct : Nat) (balance : sent = direct + accountOutflow r.savings.payment 0)
    (ok : healthFiling r g = some v) :
    v.gross14a = sent - direct ∧ (v.chartCRequired ↔ chartC g ∨ direct < sent) ∧
    ∃ x a, holderInput r = some x ∧ x.hsa = some a ∧
      a.distribution = sent - direct - v.excluded14b := by
  simp [healthFiling, Option.bind_eq_some_iff] at ok
  obtain ⟨bill, present, rfl⟩ := ok
  simp [hsaTaxes, Option.bind_eq_some_iff] at present
  obtain ⟨x, entered, _⟩ := present
  obtain ⟨a, ha, total, _⟩ := personal_hsa_lines r x entered
  refine ⟨?_, ?_, x, a, entered, ha, ?_⟩
  · change accountOutflow r.savings.payment 0 = _
    omega
  · change chartC (addMedicalReceipts g (accountOutflow r.savings.payment 0) 0) ↔ _
    rw [chart_c_receipts]
    grind
  · change a.distribution = sent - direct - excludedRollover r.savings.payment
    omega

-- California resident, single, age 23, eligible all year. Other years'
-- contributions left a balance of at least $800. No Marketplace advance.
def lowIncomeHsa (withdrawal medical personal employer rollover : Nat) : AccountHolder :=
  let q := IncomeDeductionsLaw.decemberHsa
  let h : TaxCode.Individual.Household := {filing := .single, head := {age := 23}, wages := 9000}
  let x : Personal.Input :=
    {base := {year := 2025, unresolved := [], household := h, california := California.Examples.resident 0}}
  let p := {q.payment with cashForExpensesOrPersonalUse := withdrawal
                           redepositedForSameBeneficiary :=
                             if rollover = 0 then none else some (⟨2025,9,30⟩,rollover)
                           costs := [⟨.care213d,true,true,true,false,medical,0⟩]}
  let c := {q.contribution with ageAtClose := 23
                                months := List.replicate 12 (IncomeDeductionsLaw.regularMonth true)
                                paidForYear := personal
                                employer106d := employer
                                firstFailure := none}
  let t := {q.trust with offered := personal, calendarDepositsBeforeOffer := employer}
  ⟨x, {q with trust := t, payment := p, contribution := c}, 0, medical, true⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem medical_withdrawal_still_files :
    let r := lowIncomeHsa 800 800 0 0 0
    let wages := r.owner.base.household.wages.toNat
    let standard := adultThreshold .single 0 false
    incomeDuty ⟨20250101,wages,0,false,standard,0,false,false,false,false⟩ = false ∧
    chartA wages standard = false ∧
    healthFiling r = some ⟨⟨0,0,0,0,0,0,9000,9000,0,0,0⟩,800,0,800,true,true⟩ ∧
    ((holderInput r).bind (fun x => (Personal.prepare x).toOption)).map
        (fun p => (p.h.medicalExpenses,p.state.items.medicalDifference)) = some (0,125) ∧
    healthFiling (lowIncomeHsa 800 0 0 0 0) =
      some ⟨⟨0,160,800,0,0,0,9800,9000,160,0,160⟩,800,0,0,true,true⟩ := by
  decide +kernel

-- An employer payment belongs with contributions, even if this is
-- the only HSA activity. Chart C item 2 has no minimum for a receipt.
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem contributions_and_one_cent :
    healthFiling (lowIncomeHsa 0 0 800 0 0) =
      some ⟨⟨800,0,0,0,0,0,8200,9000,0,0,0⟩,0,0,0,true,false⟩ ∧
    healthFiling (lowIncomeHsa 0 0 0 800 0) =
      some ⟨⟨0,0,0,800,0,0,9000,9800,0,0,0⟩,0,0,0,true,false⟩ ∧
    chartC (addMedicalReceipts {} 0 1) = false ∧
    chartC (addMedicalReceipts {jointSpouse := some {}} 0 1) = true := by
  decide +kernel

-- Compare an $800 trustee-to-trustee movement with an $800 receipt
-- on August 1 rolled over by September 30, the 60th day.
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem trustee_or_indirect :
    let direct := lowIncomeHsa 0 0 0 0 0
    let indirect := lowIncomeHsa 0 0 0 0 800
    hsaTaxes direct = hsaTaxes indirect ∧
    (healthFiling direct).map (fun v => (v.gross14a, v.attach8889, v.chartCRequired)) =
      some (0, false, false) ∧
    (healthFiling indirect).map (fun v => (v.gross14a, v.excluded14b, v.attach8889, v.chartCRequired)) =
      some (800, 800, true, true) ∧
    excludedRollover {indirect.savings.payment with
      redepositedForSameBeneficiary := some (⟨2025,10,1⟩,800)} = 0 := by
  decide +kernel

-- Claim only the California EITC, after establishing valid ID,
-- dependency status, residence, and California wages on Form 3514.
def withCalEarnedCredit (medical : Nat) : AccountHolder :=
  let r := lowIncomeHsa 800 medical 0 0 0
  let claim : California.EarnedClaim :=
    {earned := 9000, compensation := 9000, investments := 0, daysInCalifornia := 365,
     qualifyingChildren := 0}
  let base := r.owner.base
  let state := {base.california with claims := {earned := some claim}}
  {r with owner := {r.owner with base := {base with california := state}}}

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem medical_expense_state_credit :
    let net := fun (n : Nat) => (hsaTaxes (withCalEarnedCredit n)).map (fun b =>
      (b.usAGI, b.stateAGI, b.federalTax, b.stateTax, b.total))
    net 800 = some (9000, 9000, 0, -220, -220) ∧
    net 0 = some (9800, 9000, 160, -213, -53) := by decide +kernel

-- Form 8889, line 9 worksheet. Both lists contain dated employer
-- payments specifically allocated to the preceding year (notification
-- to employee and trustee). Ordinary calendar-year deadlines only.
structure EmployerWorksheet where
  codeW2025 : Nat
  paid2025For2024 : List (California.Date × Nat) := []
  paid2026For2025 : List (California.Date × Nat) := []
  deriving Repr, Lean.ToJson, Lean.FromJson

def employerLine9 (w : EmployerWorksheet) : Option Nat := do
  let prior := (w.paid2025For2024.map Prod.snd).sum
  let later := (w.paid2026For2025.map Prod.snd).sum
  guard (prior ≤ w.codeW2025 &&
    w.paid2025For2024.all (fun v => v.1.valid && 20250101 ≤ v.1.stamp && v.1.stamp ≤ 20250415) &&
    w.paid2026For2025.all (fun v => v.1.valid && 20260101 ≤ v.1.stamp && v.1.stamp ≤ 20260415))
  return w.codeW2025 - prior + later

theorem employer_line_nine (w : EmployerWorksheet) (n : Nat) :
    employerLine9 w = some n ↔
      (∀ v ∈ w.paid2025For2024, v.1.valid ∧ 20250101 ≤ v.1.stamp ∧ v.1.stamp ≤ 20250415) ∧
      (∀ v ∈ w.paid2026For2025, v.1.valid ∧ 20260101 ≤ v.1.stamp ∧ v.1.stamp ≤ 20260415) ∧
      (w.paid2025For2024.map Prod.snd).sum ≤ w.codeW2025 ∧
      n + (w.paid2025For2024.map Prod.snd).sum =
        w.codeW2025 + (w.paid2026For2025.map Prod.snd).sum := by
  simp [employerLine9, guard, Option.bind_eq_some_iff, List.all_eq_true]
  grind

-- Personal.prepare uses the federal employer amount in its state
-- additions. Apply the signed difference once and preserve the other
-- adjustments. This book entry affects only the state calculation.
def byEmployerYear (r : AccountHolder) (codeW line9 : Nat) : AccountHolder :=
  let state := r.owner.base.california
  let adjustment := Personal.supportAdjustment state.adjustments ((codeW : Int) - line9)
  let base := {r.owner.base with california := {state with adjustments := adjustment}}
  let c := {r.savings.contribution with employer106d := line9}
  {r with owner := {r.owner with base := base}, savings := {r.savings with contribution := c}}

theorem state_employer_amount (r : AccountHolder) (codeW line9 : Nat)
    (x : Personal.Input) (a : HSA.Account) (h : TaxCode.Individual.Household) (agi ss : Int)
    (entered : holderInput (byEmployerYear r codeW line9) = some x)
    (account : x.hsa = some a) :
    let b := x.base.california.adjustments
    let included := (HSA.compute h.head.age a).stateEarningsAndEmployer
    a.codeW = line9 ∧
    California.stateAGI h {b with otherAdditions := b.otherAdditions + included} agi ss =
      California.stateAGI h r.owner.base.california.adjustments agi ss + codeW + r.interestEarned := by
  simp [holderInput, guard, Option.bind_eq_some_iff] at entered
  obtain ⟨_, rfl⟩ := entered
  simp only [Option.some.injEq] at account
  subst a
  refine ⟨rfl, ?_⟩
  simp only [byEmployerYear, IncomeDeductionsLaw.forContribution, HSA.compute,
    Personal.supportAdjustment, California.stateAGI]
  omega

-- The employer field may be unentered (zero) or agree with the
-- worksheet. Store the reconciled amount in the returned HealthBill.
def calendarHealthFiling (r : AccountHolder) (w : EmployerWorksheet)
    (g : OtherGrounds := {}) : Option HealthFiling := do
  let line9 ← employerLine9 w
  guard (r.savings.contribution.employer106d == 0 || r.savings.contribution.employer106d == line9)
  let v ← healthFiling (byEmployerYear r w.codeW2025 line9) g
  let b := {v.bill with californiaEmployerAndInterest := w.codeW2025 + r.interestEarned}
  return {v with bill := b, attach8889 := v.attach8889 || w.codeW2025 > 0}

theorem cross_year_filing (r : AccountHolder) (w : EmployerWorksheet) (g : OtherGrounds)
    (result : HealthFiling) (ok : calendarHealthFiling r w g = some result) :
    ∃ n, employerLine9 w = some n ∧
      result.bill.californiaEmployerAndInterest = w.codeW2025 + r.interestEarned ∧
      (result.attach8889 ↔ 0 < accountOutflow r.savings.payment 0 ∨
        0 < r.savings.contribution.paidForYear ∨ 0 < n ∨ 0 < w.codeW2025) ∧
      (result.chartCRequired ↔ chartC g ∨ 0 < accountOutflow r.savings.payment 0) := by
  simp [calendarHealthFiling, guard, Option.bind_eq_some_iff] at ok
  obtain ⟨n, hn, _, v, hv, rfl⟩ := ok
  have attach := (filing_by_hsa_activity _ _ _ hv).2.1
  have received := (reconcile_hsa_payments _ _ _ (accountOutflow r.savings.payment 0)
    0 (by simp [byEmployerYear]) hv).2.1
  refine ⟨n, hn, rfl, ?_, received⟩
  simp [attach, byEmployerYear]
  grind

-- $3,800 personal contribution. Employer pays $500 in the following
-- year, designated for 2025, and the 2025 W-2 has no code W.
def fundedWorker : AccountHolder :=
  let r := lowIncomeHsa 0 0 3800 0 0
  let h := {r.owner.base.household with wages := 100000}
  {r with owner := {r.owner with base := {r.owner.base with household := h}}}

def paidInApril (day : Nat) : EmployerWorksheet :=
  {codeW2025 := 0, paid2026For2025 := [(⟨2026,4,day⟩,500)]}

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem cross_year_hsa_tax :
    let taxes := fun (v : HealthFiling) =>
      (v.bill.deducted, v.bill.californiaEmployerAndInterest, v.bill.usAGI, v.bill.stateAGI,
        v.bill.federalTax, v.bill.stateTax)
    employerLine9 (paidInApril 15) = some 500 ∧
    (calendarHealthFiling fundedWorker (paidInApril 15)).map taxes =
      some (3800, 0, 96200, 100000, 12619, 5056) ∧
    (healthFiling (byEmployerYear fundedWorker 500 500)).map taxes =
      some (3800, 500, 96200, 100500, 12619, 5102) ∧
    calendarHealthFiling fundedWorker (paidInApril 16) = none ∧
    employerLine9 ⟨500, [(⟨2025,1,1⟩,300)], [(⟨2026,4,15⟩,200)]⟩ = some 400 ∧
    employerLine9 ⟨300, [(⟨2025,4,15⟩,300)], []⟩ = some 0 ∧
    employerLine9 ⟨299, [(⟨2025,4,15⟩,300)], []⟩ = none := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

#print axioms chart_a_all_rows
#print axioms dependent_all_rows
#print axioms chart_b_any_split
#print axioms filing_plan_2025
#print axioms separate_gap
#print axioms joint_wage_entry
#print axioms wage_literal
#print axioms wage_cutoff
#print axioms duty_review
#print axioms wage_report
#print axioms nra_permission
#print axioms ordinary_joint_permission
#print axioms original_joint
#print axioms missing_joint
#print axioms joint_conversion
#print axioms actual_switch
#print axioms joint_income_entry
#print axioms chart_c_seven
#print axioms chart_c_separate_bases
#print axioms blind_and_dependent
#print axioms senior_threshold
#print axioms reached_65
#print axioms standard_over_chart
#print axioms personal_standard
#print axioms closed_conflict_range
#print axioms assessment_on_conversion
#print axioms actual_assessment_date
#print axioms actual_payment_credit
#print axioms assessment_date_disagrees
#print axioms zero_and_senior_nonfiler
#print axioms manual_assessment_difference
#print axioms manual_four_and_five
#print axioms actual_refund_date
#print axioms timely_lookback
#print axioms refund_from_withholding
#print axioms disclosed_refund_amount
#print axioms converted_withholding
#print axioms holiday_recovery
#print axioms later_claim_recent_payment
#print axioms parent_qualification
#print axioms aged_dependent
#print axioms dependent_interest
#print axioms chart_c_receipts
#print axioms personal_hsa_lines
#print axioms filing_by_hsa_activity
#print axioms reconcile_hsa_payments
#print axioms medical_withdrawal_still_files
#print axioms contributions_and_one_cent
#print axioms trustee_or_indirect
#print axioms medical_expense_state_credit
#print axioms employer_line_nine
#print axioms state_employer_amount
#print axioms cross_year_filing
#print axioms cross_year_hsa_tax
end TaxLaw.FilingAmounts
