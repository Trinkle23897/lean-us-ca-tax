import TaxLaw.CheckFederalStandard

namespace TaxLaw.ReviewedStandard
open TaxCode.Individual (Filing)
open StatutoryCheck CheckFederalStandard
open CheckFederalSenior (Adult Income Profile joint married)
open Definitions (Sight)

def amendedElection (x : Return) : Bool :=
  match x.requestedChange with
  | none => false
  | some c =>
    let consent := c.assessmentPeriodAgreed && c.consentFiledWithProperDirector &&
      c.bothSignedDeficiencyConsent && c.consistentAmendedSpouseReturn
    if c.taxpayer7122 || c.spouse7122ForCorrespondingYear then false
    else c.amendedReturnFiled && (consent || !spouseFiled x)

theorem reverse_election (x : Return) : amendedElection x = changed x := by
  cases h : x.requestedChange <;> simp [changed, amendedElection, accepted, h]
  grind

def usesItems (x : Return) :=
  if amendedElection x then !x.itemizedOnOriginalReturn else x.itemizedOnOriginalReturn

theorem original_or_valid_amendment (x : Return) : usesItems x = itemizes x := by
  simp only [usesItems, reverse_election, itemizes]
  cases changed x <;> cases x.itemizedOnOriginalReturn <;> decide

def eligible (x : Return) : Bool :=
  let residence := x.persons.residence
  let bothChanged := amendedElection x && spouseFiled x
  let limitedBySpouse := !joint x.persons && married x.persons && x.spouseItemizedOnSeparateReturn
  if usesItems x || x.shortDueToAccountingChange443a1 then false
  else (residence == .indiaArticle21 || residence == .resident) &&
    (bothChanged || !limitedBySpouse)

theorem statutory_zero_cases (x : Return) : eligible x = useStandard x := by
  simp only [eligible, useStandard, spouseUsesItems, reverse_election, original_or_valid_amendment]
  grind

def filingLimit (f : Filing) := 1575000 +
  match f with
  | .hoh => 787500
  | .qss | .mfj => 1575000
  | _ => 0

def dependentLimit (x : Return) :=
  let limit := filingLimit x.persons.filing
  let amount := (x.earnedIncludingTaxableScholarshipsCents - 90000).toNat + 135000
  if dependent x.persons then min amount limit else limit

theorem floor_plus_excess (x : Return) : dependentLimit x = basic x := by
  have base : filingLimit x.persons.filing = baseCents x.persons.filing := by
    cases x.persons.filing <;> decide
  simp only [dependentLimit, basic, base]
  split <;> omega

def blindClaim : Sight → Bool
  | .totallyBlind => true
  | .doesNotQualify => false
  | .measured v _ brief =>
    brief || (v.denominator != 0 && (v.widestFieldTenthsOfDegree ≤ 200 ||
      v.betterEyeWithCorrectionNumerator ≤ v.denominator / 10))

theorem corrected_eye_and_field (s : Sight) : blindClaim s = Definitions.sight s := by
  cases s <;> simp [blindClaim, Definitions.sight, Definitions.blind]
  grind

def boxes (a : Adult) (endDate : California.Date) (s : Sight) : Nat :=
  let sightCount := if blindClaim s then 1 else 0
  if (California.Statute.tomorrow endDate).stamp < a.birthday65.stamp then sightCount
  else 1 + sightCount

theorem both_boxes (a : Adult) (d : California.Date) (s : Sight) :
    boxes a d s = additionUnits a d s := by
  simp only [boxes, corrected_eye_and_field, additionUnits, CheckFederalSenior.aged, decide_eq_true_eq]
  grind

def otherSpouse (x : Return) : Nat :=
  let p := x.persons
  match p.spouse with
  | some s =>
    let qualifiesSeparately := s.incomeAfterCommunityAllocation != .hasGross &&
      !s.adult.claimableByAnother && s.adult.numberOnReturn != .absent &&
      p.residence != .otherNonresident && married p
    if qualifiesSeparately || joint p then
      boxes s.adult (CheckFederalSenior.spouseClose p) x.spouseSightAtCloseOrDeath
    else 0
  | none => 0

theorem spouse_age_and_blindness (x : Return) : otherSpouse x = spouseUnits x := by
  cases h : x.persons.spouse <;>
    simp [otherSpouse, spouseUnits, CheckFederalSenior.spouseClaim, both_boxes, h]
  grind

def allowance (x : Return) : Nat :=
  let p := x.persons
  let count := otherSpouse x + boxes p.taxpayer (CheckFederalSenior.close p) x.sightAtCloseOrDeath
  let bonus := if !married p && p.filing != .qss then 40000 else 0
  if eligible x then (160000 + bonus) * count + dependentLimit x else 0

theorem standard_sum (x : Return) : allowance x = standard x := by
  simp only [allowance, standard, statutory_zero_cases, floor_plus_excess,
    spouse_age_and_blindness, both_boxes]
  cases married x.persons <;> by_cases h : x.persons.filing = .qss <;>
    simp [h, Nat.add_comm, Nat.mul_comm]

/-- Use the part of the $100,000 phaseout range remaining and the
    separately checked count of qualified seniors under §151. -/
def seniorDeduction (p : Profile) (i : Income) :=
  let limit : Int := if joint p then 15000000 else 7500000
  let remaining := (limit + 10000000 - max (CheckFederalSenior.modified i) limit).toNat
  CheckFederalSenior.numberQualified p * (remaining * 6)

theorem senior_amount (p : Profile) (i : Income) :
    seniorDeduction p i = (CheckFederalSenior.compute p i).enhancedHundredthsOfCent := by
  have unit (m n : Int) :
      (n+10000000-max m n).toNat * 6 = 60000000 - 6*(m-n).toNat := by omega
  simp only [seniorDeduction, CheckFederalSenior.compute, CheckFederalSenior.eachHundredths, unit]
  exact Nat.mul_comm _ _

def balance (x : Return) : Assessment :=
  let d := x.deductions
  let personal := seniorDeduction x.persons x.income
  let disaster := d.qualifiedNetDisaster165h6BCents
  let schedule1A := personal + 100 * (d.tips224Cents + d.overtime225Cents + d.interest163h4Cents)
  let selected := if usesItems x then d.remainingItemizedCents else allowance x
  let costs := 100 * (disaster + x.income.aboveLineCents + selected + d.section199ACents)
  ⟨amendedElection x, usesItems x, allowance x, d.remainingItemizedCents, personal, disaster,
    x.income.grossCents * 100 - costs - schedule1A, boxReview x⟩

theorem gross_less_deductions (x : Return) : balance x = assess x := by
  simp only [balance, assess, senior_amount, standard_sum, reverse_election,
    original_or_valid_amendment, CheckFederalSenior.agi]
  congr 1
  omega

def predict : Facts → Outcome Result
  | .entity g chapterOne => .special (.entity (g + -(chapterOne : Int)))
  | .individual x =>
    if documented x then .ordinary (.individual (balance x)) else .needs verify

theorem proved (x : Facts) : taxable.run x = predict x := by
  change run x = predict x
  cases x with
  | entity g d => simp [run, predict, Int.sub_eq_add_neg]
  | individual t => simp only [run, predict, gross_less_deductions]

end TaxLaw.ReviewedStandard
