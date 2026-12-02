import TaxLaw.CheckFederalStatus

namespace TaxLaw.ReviewedFiling
open StatutoryCheck CheckFederalSurvivor CheckFederalStatus
open CheckFederalMarriage (Child Household)
open California (Date)

/-- Is any civil or statutory death date available before the cutoff?
    Comparing two cutoffs locates the earliest date in the two prior years. -/
def deathBefore (d : Death) (cut : Nat) : Bool :=
  match d with
  | .actual a => decide (a.stamp < cut)
  | .missing6013f3In112Zone untilDate a t vietnam =>
    let byThen := fun (q : Date) => decide (q.stamp < cut ∧ q.stamp ≤ untilDate.stamp)
    a.any byThen || (!vietnam && t.any fun e => byThen (Procedure.months e 24))

theorem death_candidates (d : Death) (cut : Nat) :
    deathBefore d cut = true ↔ ∃ q ∈ eligibleDays d, q < cut := by
  cases d with
  | actual a => simp [deathBefore, eligibleDays]
  | missing6013f3In112Zone last civil termination vn =>
    cases civil <;> cases termination <;> cases vn <;>
      simp [deathBefore, eligibleDays] <;> try grind
    constructor
    · rintro (⟨early, confirmed⟩ | ⟨early, confirmed⟩)
      · exact ⟨_, ⟨.inl rfl, confirmed⟩, early⟩
      · exact ⟨_, ⟨.inr rfl, confirmed⟩, early⟩
    · rintro ⟨_, ⟨(rfl | rfl), confirmed⟩, early⟩
      · exact .inl ⟨early, confirmed⟩
      · exact .inr ⟨early, confirmed⟩

def qualifyingDeath (begin : Date) (w : Survivor) : Bool :=
  let sameTaxPeriods := match w.deathYearPeriods with
    | .other => false
    | .sameOpeningDifferentEndsOnlyByDeath shortYear => !shortYear
    | .identical => true
  deathBefore w.spouse begin.stamp && !deathBefore w.spouse w.earlierYearStart.stamp &&
    sameTaxPeriods && !w.eitherSpouseNonresidentAfterElectionsInDeathYear && !w.marriedAgainBeforeClose

theorem two_prior_years (begin : Date) (w : Survivor) :
    qualifyingDeath begin w = true ↔ possible w begin = true := by
  have lower : (!deathBefore w.spouse w.earlierYearStart.stamp) = true ↔
      ∀ j ∈ eligibleDays w.spouse, w.earlierYearStart.stamp ≤ j := by
    have := death_candidates w.spouse w.earlierYearStart.stamp
    cases h : deathBefore w.spouse w.earlierYearStart.stamp <;> simp_all
  simp only [qualifyingDeath, Bool.and_eq_true, lower, death_candidates,
    eligible_years, earlierMarriage, immediatelyPrior]
  cases w.deathYearPeriods <;> simp <;> grind

def majority (paid other : Nat) := decide ((other + paid) / 2 < paid)

theorem majority_of_total (paid other : Nat) :
    majority paid other = true ↔ paid > other := by simp only [majority, decide_eq_true_eq]; omega

def fullChild (h : Household) (member : Child × Details) : Bool :=
  match member.1.relation with
  | .byBirth | .adopted | .step | .lawfulPlacementForAdoption =>
    member.2.dependencyIgnoring152b1b2d1B &&
      member.1.days h.firstDay h.lastDay == member.1.sharedPrincipalHomeDays
  | _ => false

theorem qualifying_survivor_child (h : Household) (m : Child × Details) :
    fullChild h m = true ↔ survivesWith h m = true := by
  rw [full_year_child]
  cases e : m.1.relation <;> simp [fullChild, survivesUnder, e] <;> grind

def memberPath (h : Household) (member : Child × Details) : Bool :=
  let (c, evidence) := member
  let ordinary := match c.dependentClass with
    | .qualifyingRelative | .qualifyingChild => true
    | _ => false
  let child := (!evidence.marriedAtClose || !evidence.failsJointOrCitizenshipTest) &&
    evidence.qualifyingChildIgnoringRelease152e
  (ordinary || child) && !evidence.dependsOnlyViaSharedHomeOrMultipleSupport &&
    decide (c.days h.firstDay h.lastDay / 2 < c.sharedPrincipalHomeDays)

theorem qualifying_home_member (h : Household) (m : Child × Details) :
    memberPath h m = true ↔ headWith h m = true := by
  rcases m with ⟨c,d⟩
  have half : c.days h.firstDay h.lastDay / 2 < c.sharedPrincipalHomeDays ↔
      2*c.sharedPrincipalHomeDays > c.days h.firstDay h.lastDay := by omega
  cases e : c.dependentClass <;> simp [memberPath, headWith, half, e] <;> grind

def parentPath (h : Household) (p : ParentHome) :=
  majority p.ownExpensesCents p.othersExpensesCents &&
    p.principalHomeDays == parentDays h p && !p.onlyByMultipleSupport && p.dependentUnder151

theorem parents_residing_elsewhere (h : Household) (p : ParentHome) :
    parentPath h p = true ↔ supports h p = true := by
  simp only [parentPath, supports, Bool.and_eq_true, majority_of_total, decide_eq_true_eq]
  grind

def ownHome (x : Facts) := majority x.household.costsPaidByTaxpayerCents
    x.household.costsPaidByOthersCents && x.household.maintainedAsTaxpayerHome

def widowedPath (x : Facts) :=
  (pairs x).any (fullChild x.household) && ownHome x && x.survivor.any (qualifyingDeath x.household.firstDay)

def qualifiesHome (x : Facts) :=
  x.parents.any (parentPath x.household) || ((pairs x).any (memberPath x.household) && ownHome x)

def classified2025 (x : Facts) : Status :=
  let alone := CheckFederalMarriage.livedApart x.household || x.household.unionAtMeasurement != .marriage
  let headEligible := qualifiesHome x && (x.spouseNonresidentDuringYear || alone) && !x.taxpayerNonresidentDuringYear
  let ordinary : TaxCode.Individual.Filing := if alone then .single else
    if x.household.separateReturn then .mfs else .mfj
  ⟨if widowedPath x then .qss else if headEligible then .hoh else ordinary,
    alone, x.taxpayerNonresidentDuringYear⟩

def predict (x : Facts) : Outcome Status :=
  if valid x then .ordinary (classified2025 x) else .needs missing

theorem personal_household (x : Facts) : ownHome x = true ↔ keptHome x.household = true := by
  simp [ownHome, keptHome, majority_of_total, and_comm]

theorem surviving_priority (x : Facts) : widowedPath x = true ↔ survivor x = true := by
  simp only [widowedPath, survivor, Bool.and_eq_true, personal_household,
    List.any_eq_true, qualifying_survivor_child]
  cases x.survivor <;> simp [two_prior_years] <;> grind

theorem order_of_statuses (x : Facts) : choose x = classified2025 x := by
  have alone : (CheckFederalMarriage.livedApart x.household ||
      x.household.unionAtMeasurement != .marriage) = unmarried x := by
    simp [unmarried, Bool.or_comm]
  simp only [classified2025, choose, head, qualifiesHome, alone, surviving_priority,
    Bool.and_eq_true, Bool.or_eq_true, personal_household, List.any_eq_true,
    qualifying_home_member, parents_residing_elsewhere]
  cases survivor x <;> simp <;> grind

theorem proved (x : Facts) : statuses.run x = predict x := by
  change run x = predict x
  simp only [run, predict, order_of_statuses]

end TaxLaw.ReviewedFiling
