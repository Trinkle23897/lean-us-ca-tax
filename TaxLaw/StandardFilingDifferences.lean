import TaxLaw.ReviewedStandard

namespace TaxLaw.StandardFilingDifferences
open Lean StatutoryCheck CheckFederalStandard CheckFederalSenior

/-- Filing status and dependency (including §152(b)(3)) must be established.
    This additional fact is needed only for a §7703-married head of household. -/
structure Input where
  filing : Return
  spouseNonresidentAnyPartWithoutResidentElection : Option Bool := none
  deriving Repr, ToJson, FromJson

/-- Compare the ordinary standard deduction in cents. Keep any disaster
    deduction separate, including on Publication 519 Worksheet 5-1 line 6. -/
structure Comparison where
  statutoryCents : Nat
  worksheetCents : Nat
  usingPublication519 : Bool
  deriving Repr, DecidableEq, ToJson

def india (x : Return) := x.persons.residence == .indiaArticle21

def worksheetBase (x : Return) :=
  let e := x.earnedIncludingTaxableScholarshipsCents
  let cut := if india x then 75000 else 90000
  let cap := baseCents x.persons.filing
  if dependent x.persons then min cap (if e > cut then (e + 45000).toNat else 135000)
  else cap

def gap (x : Return) :=
  let e := x.earnedIncludingTaxableScholarshipsCents
  if india x && dependent x.persons && 75000 < e && e < 90000 then (90000 - e).toNat else 0

theorem worksheet_window (x : Return) : worksheetBase x + gap x = basic x := by
  have cap : 135000 ≤ baseCents x.persons.filing := by cases x.persons.filing <;> decide
  unfold worksheetBase gap basic
  cases dependent x.persons <;> cases india x <;> simp <;> split <;> (try split) <;> omega

-- Form 1040 line 12d. Worksheet 5-1 line 5 counts only the filer.
def spouseBox (x : Return) :=
  let p := x.persons
  !india x && (joint p || (p.filing == .mfs && p.spouse.any (fun s =>
    !s.filedOwnReturn && s.incomeAfterCommunityAllocation == .noIncome &&
    !s.adult.claimableByAnother)))

def printed (x : Return) (base own other : Nat) :=
  let f := x.persons.filing
  let rate := if f == .single || f == .hoh then 200000 else 160000
  base + rate * (own + if spouseBox x then other else 0)

def checkSpouse := "Verify the spouse's nonresident period, any resident election, and independent head-of-household eligibility."
def checkScope := "Verify the 2025 filing year, form, spouse identification and itemization before comparing the two worksheets."

def compareAmounts (u : Input) (legal sheet : Nat) : Outcome Comparison :=
  let x := u.filing
  let p := x.persons
  let head := p.filing == .hoh && married p
  if !documented x then .needs CheckFederalStandard.verify
  else if !india x && p.residence != .resident then .outside
  else if p.household.firstDay.stamp != 20250101 || p.household.lastDay.stamp != 20251231 ||
      (india x && (p.filing == .hoh || joint p)) then .needs checkScope
  else if head && u.spouseNonresidentAnyPartWithoutResidentElection != some true then .needs checkSpouse
  else if !itemizes x && head && spouseUsesItems x then .needs checkScope
  else if !useStandard x then .outside
  else if !joint p && married p && p.spouse.any (fun s =>
      s.adult.numberOnReturn == .absent && !s.adult.claimableByAnother &&
      s.incomeAfterCommunityAllocation != .hasGross &&
      0 < additionUnits s.adult (spouseClose p) x.spouseSightAtCloseOrDeath) then .needs checkScope
  else if legal == sheet then .ordinary ⟨legal,sheet,india x⟩
  else .special ⟨legal,sheet,india x⟩

def calculate (u : Input) :=
  let x := u.filing
  let own := additionUnits x.persons.taxpayer (close x.persons) x.sightAtCloseOrDeath
  compareAmounts u (standard x) (printed x (worksheetBase x) own (spouseUnits x))

def predict (u : Input) :=
  let x := u.filing
  let own := ReviewedStandard.boxes x.persons.taxpayer (close x.persons) x.sightAtCloseOrDeath
  compareAmounts u (ReviewedStandard.allowance x) (printed x
    (ReviewedStandard.dependentLimit x - gap x) own (ReviewedStandard.otherSpouse x))

theorem agrees (u : Input) (y : Outcome Comparison) :
    calculate u = y ↔ y = predict u := by
  simp only [calculate,predict,ReviewedStandard.standard_sum,ReviewedStandard.floor_plus_excess,
    ReviewedStandard.both_boxes,ReviewedStandard.spouse_age_and_blindness,
    ← worksheet_window, Nat.add_sub_cancel]
  exact eq_comm

def under65 : Adult := ⟨⟨2045,4,30⟩,.citizenSSNByDeadline,false⟩

def sampleReturn (p : Profile) (wages : Nat := 5000000) : Return :=
  ⟨p,⟨wages,0,0,0,0⟩,wages,false,.doesNotQualify,.doesNotQualify,
    false,false,none,⟨0,0,0,0,0,0⟩⟩

def separateExample (filed : Bool) (income : Definitions.IncomeStatus) : Input :=
  let p := {couple with
    filing := .mfs, household := {couple.household with separateReturn := true},
    taxpayer := under65, spouse := some ⟨senior,income,filed⟩}
  ⟨sampleReturn p, none⟩

def headExample (nonresident : Option Bool) : Input :=
  let h := {CheckFederalMarriage.released with
    spouseMemberDaysInLastSixMonths := 1, costsPaidByTaxpayerCents := 2000000,
    costsPaidByOthersCents := 500000, children := [⟨.byBirth,.qualifyingChild,365,none,none⟩]}
  let p := {couple with
    filing := .hoh, household := h, dependents := [.qualifyingChildWithTin],
    spouse := some ⟨{under65 with numberOnReturn := .tin},.hasGross,false⟩}
  ⟨sampleReturn p, nonresident⟩

def studentExample (earnedCents : Nat) : Input :=
  let h := {couple.household with unionAtMeasurement := .noMarriage, spouseMemberDaysInLastSixMonths := 0}
  let a : Adult := ⟨⟨2070,4,30⟩,.employmentSSNByDeadline,true⟩
  let p := {couple with
    filing := .single, residence := .indiaArticle21, household := h, taxpayer := a, spouse := none}
  ⟨sampleReturn p earnedCents,none⟩

def standardReadings := rule (fun u y => y = predict u) calculate agrees (headExample (some true))

theorem amounts_agree (u : Input) : standardReadings.run u = predict u := (agrees u _).mpr rfl

theorem separate_and_head :
    calculate (separateExample false .noIncome) = .ordinary ⟨1735000,1735000,false⟩ ∧
    calculate (separateExample true .noIncome) = .special ⟨1735000,1575000,false⟩ ∧
    calculate (separateExample false .excludedOnly) = .special ⟨1735000,1575000,false⟩ ∧
    calculate (separateExample false .hasGross) = .ordinary ⟨1575000,1575000,false⟩ ∧
    calculate (headExample (some true)) = .special ⟨2522500,2562500,false⟩ ∧
    calculate (headExample none) = .needs checkSpouse ∧
    numberQualified (headExample (some true)).filing.persons = 0 := by decide +kernel

theorem limitations :
    let s := (studentExample 80000).filing
    let d := {s.persons.taxpayer with claimableByAnother := false}
    let f := (separateExample true .noIncome).filing
    let h := (headExample (some true)).filing
    let other := {under65 with numberOnReturn := .tin}
    let hdr := {h.persons with spouse := some ⟨other,.hasGross,true⟩}
    calculate ⟨{s with persons := {s.persons with taxpayer := d}},none⟩ =
      .ordinary ⟨1575000,1575000,true⟩ ∧
    calculate ⟨{s with itemizedOnOriginalReturn := true},none⟩ = .outside ∧
    calculate ⟨{f with spouseItemizedOnSeparateReturn := true},none⟩ = .outside ∧
    calculate ⟨{h with persons := hdr, spouseItemizedOnSeparateReturn := true},some true⟩ =
      .needs checkScope := by decide +kernel

theorem worksheet_5_1 :
    calculate (studentExample 75000) = .ordinary ⟨135000,135000,true⟩ ∧
    calculate (studentExample 75001) = .special ⟨135000,120001,true⟩ ∧
    calculate (studentExample 80000) = .special ⟨135000,125000,true⟩ ∧
    calculate (studentExample 89999) = .special ⟨135000,134999,true⟩ ∧
    calculate (studentExample 90000) = .ordinary ⟨135000,135000,true⟩ ∧
    calculate (studentExample 90001) = .ordinary ⟨135001,135001,true⟩ := by decide +kernel

-- 2025 Instructions for Form 1040, p. 33, and Pub. 501, pp. 23-24.
theorem printed_examples :
    let spouse := {senior with birthday65 := ⟨2025,2,14⟩}
    let survivor d := sampleReturn {couple with
      taxpayer := under65, spouse := some ⟨spouse,.hasGross,false⟩,
      household := {couple.household with
        spouseDeath := some ⟨2025,2,d⟩, spouseMemberDaysInLastSixMonths := 0}}
    let s := (studentExample 15000).filing
    let child := {s.persons.taxpayer with birthday65 := ⟨2074,4,30⟩, numberOnReturn := .citizenSSNByDeadline}
    let resident := {s with
      income := ⟨93000,0,0,0,0⟩, persons := {s.persons with residence := .resident, taxpayer := child}}
    calculate ⟨survivor 12,none⟩ = .ordinary ⟨3150000,3150000,false⟩ ∧
    calculate ⟨survivor 13,none⟩ = .ordinary ⟨3310000,3310000,false⟩ ∧
    calculate ⟨resident,none⟩ = .ordinary ⟨135000,135000,false⟩ := by decide +kernel

end TaxLaw.StandardFilingDifferences
