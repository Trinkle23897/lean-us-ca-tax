import TaxLaw.CheckCaliforniaDeficiency
import TaxLaw.CheckEffective
import TaxLaw.CheckCaliforniaTerms

namespace TaxLaw.IndependentCaliforniaTerms
open CheckCaliforniaTerms StatutoryCheck

/-- Test RTC §17016 by encoding a positive remainder as the odd integer
    between successive whole-month counts. No conversion to days is needed. -/
def predictResident (x : CheckCalifornia.Presence) : Outcome CheckCalifornia.Presumption :=
  let position := 2*x.wholeMonthsInState + if x.positiveRemainingFraction then 1 else 0
  if position ≤ 18 then .outside
  else if 24 < position then .needs "Aggregate California months in one taxable year"
  else if x.adjudicatorAcceptedTemporaryOrTransitoryEvidence then .special .presumptionOvercome
  else .ordinary .presumedResident

theorem resident_agrees (x : CheckCalifornia.Presence) :
    CheckCalifornia.residence.run x = predictResident x := by
  change CheckCalifornia.residenceRun x = _
  rcases x with ⟨months, extra, evidence⟩
  cases extra <;> simp [CheckCalifornia.residenceRun, CheckCalifornia.resolveCases,
    predictResident] <;> grind

theorem nine_months_exactly :
    CheckCalifornia.residenceRun ⟨9,false,false⟩ = .outside ∧
    CheckCalifornia.residenceRun ⟨9,true,false⟩ = .ordinary .presumedResident ∧
    CheckCalifornia.residenceRun ⟨9,true,true⟩ = .special .presumptionOvercome := by
  decide +kernel

/-- Express geographical inclusions under RTC §17017. -/
def predictPlace : Usage → Outcome Bool
  | .geographic .state | .geographic .dc | .geographic .possession => .ordinary true
  | .geographic .foreign => .ordinary false
  | .otherSense => .outside

theorem place_agrees (x : Usage) : unitedStates.run x = predictPlace x := by
  cases x with
  | geographic p => cases p <;> rfl
  | otherSense => rfl

/-- For RTC §17029 a saved right or liability can still be enforced
    when the enforcement action itself starts after repeal. -/
def predictRepeal (x : ConstructionLaw.Repeal) : Outcome Protection :=
  if x.arose.valid ∧ x.repealed.valid then
    let prior :=
      if x.repealed.stamp < x.arose.stamp then some false
      else if x.repealed.stamp = x.arose.stamp then x.occurredFirstSameDay
      else some true
    match prior with
    | none => .needs orderQuestion
    | some false => .ordinary .noPriorItemShown
    | some true =>
      match x.item with
      | .liability => .ordinary .enforceLiabilityAsBefore
      | .right => .ordinary .enforceRightAsBefore
      | .act | .civilSuit | .civilProceeding => .ordinary .unaffected
  else .needs datesQuestion

theorem repeal_agrees (x : ConstructionLaw.Repeal) :
    preserve.run x = predictRepeal x := by
  change savings x = _
  have hItem : (match x.item with
      | .liability => Outcome.ordinary Protection.enforceLiabilityAsBefore
      | .right => .ordinary .enforceRightAsBefore
      | .act | .civilSuit | .civilProceeding => .ordinary .unaffected) =
      .ordinary (protectedItem x.item) := by cases x.item <;> rfl
  unfold predictRepeal
  rw [hItem]
  cases h : x.occurredFirstSameDay with
  | none => simp [savings, ConstructionLaw.antedates, h]; grind
  | some earlier => cases earlier <;> simp [savings, ConstructionLaw.antedates, h] <;> grind

def laterSuit : ConstructionLaw.Repeal :=
  ⟨.civilSuit,⟨2025,7,2⟩,⟨2025,7,1⟩,none⟩

theorem suit_after_repeal :
    savings laterSuit = .ordinary .noPriorItemShown ∧
    savings {laterSuit with item := .liability, arose := ⟨2025,6,30⟩} =
      .ordinary .enforceLiabilityAsBefore ∧
    savings {laterSuit with item := .right, arose := ⟨2025,7,1⟩} = .needs orderQuestion := by
  decide +kernel

open CheckEffective

/-- A window includes its first date and excludes the optional cutoff. -/
def testWindow (x : ChangeFacts) (w : Window) : CheckEffective.Effect :=
  let measured := match w.clock with
    | .event => x.event.stamp
    | .taxableYearBeginning => x.yearBegins.stamp
  let within := if measured < w.first.stamp then false else
    match w.before with
    | none => true
    | some untilDate => decide (measured < untilDate.stamp)
  ⟨w, within⟩

theorem compare_window (x : ChangeFacts) (w : Window) :
    w.compare x = testWindow x w := by
  cases hw : w.clock <;> cases hb : w.before <;>
    simp [Window.compare, testWindow, hw, hb] <;> grind

/-- RTC §17034 classifies each change to the Personal Income Tax Law.
    A more specific timing rule in the act takes priority. -/
def personalWindow (x : ChangeFacts) : Window :=
  match x.change with
  | .imposition | .computation | .additionsOnly | .penalties | .creditAllowance =>
    ⟨.taxableYearBeginning,⟨x.effective.year,1,1⟩,none⟩
  | .other => ⟨.event,x.effective,none⟩

def predictTiming (x : ChangeFacts) : Outcome CheckEffective.Effect :=
  if x.partAffected = .personalIncome then
    if x.yearBegins.valid2025 ∧ x.event.valid ∧ x.effective.valid then
      match x.actProvides with
      | .express w =>
        let validEnd := match w.before with
          | none => true
          | some bound => bound.valid && decide (w.first.stamp < bound.stamp)
        if validEnd && w.first.valid then .special (testWindow x w)
        else incomplete
      | .differentTest => incomplete
      | .absent => .ordinary (testWindow x (personalWindow x))
    else incomplete
  else .outside

theorem timing_agrees (x : ChangeFacts) :
    (timing .personalIncome).run x = predictTiming x := by
  change period .personalIncome x = _
  by_cases hp : x.partAffected = .personalIncome
  · have pick : choose x = personalWindow x := by
      cases hc : x.change <;> simp [choose, personalWindow, hc, hp, annual, eventWindow]
    cases h : x.actProvides with
    | express w =>
      cases hb : w.before <;> simp [period, usable, predictTiming, hp, h, hb, compare_window] <;> grind
    | differentTest => simp [period, usable, predictTiming, hp, h]
    | absent => simp [period, usable, predictTiming, hp, h, pick, compare_window]; grind
  · simp [period, predictTiming, hp]

def octoberChange : ChangeFacts :=
  ⟨.personalIncome,.creditAllowance,0,⟨2025,10,1⟩,⟨2025,1,1⟩,⟨2025,9,30⟩,.absent⟩

theorem october_retrospective_credit :
    period .personalIncome octoberChange = .ordinary ⟨annual 2025,true⟩ ∧
    period .personalIncome {octoberChange with change := .other} =
      .ordinary ⟨eventWindow ⟨2025,10,1⟩,false⟩ ∧
    period .personalIncome {octoberChange with actProvides := .express (annual 2026)} =
      .special ⟨annual 2026,false⟩ := by decide +kernel

def predictSeries (x : IndexYear) : Outcome ConstructionLaw.Series :=
  if x.otherIndexGoverns then .outside
  else .ordinary (if 1984 ≤ x.beginsIn then .allUrbanRentalEquivalent else .allUrbanOriginal)

theorem series_agrees (x : IndexYear) : series.run x = predictSeries x := by
  change indexFor x = _
  unfold indexFor predictSeries ConstructionLaw.annualIndex
  grind

theorem series_cutoff :
    indexFor ⟨1983,false⟩ = .ordinary .allUrbanOriginal ∧
    indexFor ⟨1984,false⟩ = .ordinary .allUrbanRentalEquivalent ∧
    indexFor ⟨2025,false⟩ = .ordinary .allUrbanRentalEquivalent := by
  decide +kernel

end TaxLaw.IndependentCaliforniaTerms
