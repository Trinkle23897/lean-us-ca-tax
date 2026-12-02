import TaxLaw.CheckFederalStatus
import TaxLaw.CheckFederalStandard
import TaxLaw.CheckLosses
import TaxLaw.RateBasis

namespace TaxLaw.FilingDisputes
open StatutoryCheck
open TaxCode.Individual (Filing)
open CheckFederalStandard (Assessment)
open CheckFederalSenior (Adult Profile)

def younger : Adult := ⟨⟨2066,6,1⟩, .employmentSSNByDeadline, false⟩

def individual : Profile :=
  ⟨⟨⟨2025,1,1⟩,⟨2025,12,31⟩,none,.noMarriage,true,true,0,0,0,[]⟩,
   .single, .resident, younger, none, none, []⟩

def salary (person : Profile) (dollars : Nat) : CheckFederalStandard.Return :=
  let cents := (dollars * 100 : Nat)
  ⟨person, ⟨cents, 0, 0, 0, 0⟩, cents, false, .doesNotQualify, .doesNotQualify,
   false, false, none, ⟨0, 0, 0, 0, 0, 0⟩⟩

def fromRule (x : CheckFederalStandard.Return) : Option Assessment :=
  match CheckFederalStandard.taxable.run (.individual x) with
  | .ordinary (.individual a) => some a
  | _ => none

def deduction (x : CheckFederalStandard.Return) := (fromRule x).map (fun a => a.standardCents / 100)

/-- All examples have ordinary income and integral taxable dollars. -/
def line16 (filing : Filing) (taxableDollars : Nat) : Int :=
  (Taxable.rateReadings filing ⟨taxableDollars, 0, 0, 0, 0, 0⟩).2.1

def tax (x : CheckFederalStandard.Return) :=
  (fromRule x).map (fun a => line16 x.persons.filing (a.signedTaxableHundredths.toNat / 10000))

def student (income : Nat) (dependent : Bool) :=
  let p := {individual with residence := .indiaArticle21, taxpayer := {younger with claimableByAnother := dependent}}
  salary p income

/-- Pub. 519 Worksheet 5-1, lines 3 and 4 as printed. -/
def printedIndiaLimit (earned : Nat) := min 15750 (if earned > 750 then earned + 450 else 1350)

theorem treaty_dependent_interval (earned : Nat) :
    printedIndiaLimit earned < min 15750 (max 1350 (earned + 450)) ↔
      750 < earned ∧ earned < 900 := by
  unfold printedIndiaLimit
  split <;> omega

theorem treaty_worksheet_amounts :
    deduction (student 800 true) = some 1350 ∧ printedIndiaLimit 800 = 1250 ∧
    deduction (student 32000 false) = some 15750 ∧
    tax (student 32000 false) = some 1715 ∧ line16 .single (32000 - 15000) = 1805 := by
  decide +kernel

/-- A resident maintains a parent's separate home. The spouse spent
    part of the year as a nonresident. No all-year election or §7703(b)
    child test applies. The spouse does not itemize. -/
def nonresidentSpouse : CheckFederalStatus.Facts :=
  let household := {individual.household with unionAtMeasurement := .marriage}
  ⟨household, [], none, [⟨365, none, 1800000, 1200000, true, false⟩], false, true⟩

def blindHead : CheckFederalStandard.Return :=
  let p := {individual with
    household := nonresidentSpouse.household
    filing := (CheckFederalStatus.choose nonresidentSpouse).filing
    spouse := some ⟨younger, .hasGross, false⟩}
  {salary p 140000 with sightAtCloseOrDeath := .totallyBlind}

theorem special_head_still_married_under_7703 :
    CheckFederalStatus.statuses.run nonresidentSpouse = .ordinary ⟨.hoh, false, false⟩ ∧
    CheckFederalSenior.married blindHead.persons = true ∧
    deduction blindHead = some 25225 ∧ tax blindHead = some 18654 ∧
    line16 .hoh (140000 - 25625) = 18558 := by
  refine ⟨rfl, ?_⟩
  decide +kernel

def refundOnlySpouse : CheckFederalStandard.Return :=
  let p := {individual with
    household := {individual.household with unionAtMeasurement := .marriage}
    filing := .mfs
    spouse := some ⟨CheckFederalSenior.senior, .noIncome, true⟩}
  salary p 140000

theorem separate_aged_spouse_checkbox :
    (fromRule refundOnlySpouse).map Assessment.separateSpouseCheckboxReview = some true ∧
    deduction refundOnlySpouse = some 17350 ∧ tax refundOnlySpouse = some 22283 ∧
    line16 .mfs (140000 - 15750) = 22667 := by decide +kernel

/-- A son who qualifies for both §2 dependency tests. His father died
    in the preceding taxable year, when the parents could have filed jointly. -/
def survivorHouse (days : Nat) : CheckFederalStatus.Facts :=
  let h := {individual.household with
    children := [⟨.byBirth, .qualifyingChild, days, none, none⟩]
    costsPaidByTaxpayerCents := 1800000
    costsPaidByOthersCents := 1200000}
  ⟨h, [⟨true, true, false, false, false⟩],
    some ⟨⟨2023,1,1⟩, .actual ⟨2024,10,2⟩, false, false, .sameOpeningDifferentEndsOnlyByDeath false⟩,
    [], false, false⟩

theorem different_home_periods :
    CheckFederalStatus.statuses.run (survivorHouse 365) = .ordinary ⟨.qss, true, false⟩ ∧
    CheckFederalStatus.statuses.run (survivorHouse 183) = .ordinary ⟨.hoh, true, false⟩ := by
  exact ⟨rfl, rfl⟩

def widowedReturn : CheckFederalStandard.Return :=
  let person := {individual with
    household := (survivorHouse 365).household
    filing := (CheckFederalStatus.choose (survivorHouse 365)).filing
    taxpayer := CheckFederalSenior.senior}
  salary person 125000

theorem joint_rates_ordinary_phaseout :
    deduction widowedReturn = some 33100 ∧
    (fromRule widowedReturn).map Assessment.seniorHundredths = some 30000000 ∧
    tax widowedReturn = some 10194 ∧ line16 .qss (125000 - 33100 - 6000) = 9834 := by
  decide +kernel

/-- FEMA-4893-DR, Alaska, October 8–13, 2025. The declaration is
    public. The uninsured personal property and wages are synthetic. -/
def octoberStorm : DamageLaw.YearNet :=
  ⟨[⟨4893, ⟨2025,10,11⟩, .stafford401MajorInArea ⟨2025,10,8⟩, true, false, false, false,
      [⟨25000,25000,10000,0,0,false⟩]⟩], 0, 140000⟩

def afterRelief (x : DamageLaw.YearNet) : Option CheckFederalStandard.Return :=
  match (CheckLosses.losses .federal).run (.personal x) with
  | .ordinary (.personal y) =>
    let r := salary individual x.adjustedIncomeBothIfJoint
    some {r with deductions := {r.deductions with qualifiedNetDisaster165h6BCents := 100*y.usableEitherElection}}
  | _ => none

theorem late_2025_storm_reaches_taxable_income :
    (afterRelief octoberStorm).map (fun r => r.deductions.qualifiedNetDisaster165h6BCents) = some 950000 ∧
    (afterRelief octoberStorm).bind deduction = some 15750 ∧
    (afterRelief octoberStorm).bind tax = some 20387 ∧
    tax (salary individual 140000) = some 22667 := by decide +kernel

end TaxLaw.FilingDisputes
