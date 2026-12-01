import TaxLaw.CheckFederalStockExclusion
import TaxLaw.CheckWorksheetEducation
import TaxLaw.CheckWorksheetSchedule1A
import TaxLaw.CheckStateIncome
import TaxLaw.LegacyPlanBasis
import TaxLaw.CheckFederalCaliforniaSavings
import TaxLaw.CheckLosses
import TaxLaw.CheckFederalStandard

namespace TaxLaw.IncomeAmounts

section Stock
open CheckFederalStockExclusion

def filingApart : Year :=
  let p := CheckFederalSenior.couple
  let a := {p with filing := .mfs,
                   spouse := p.spouse.map fun v => {v with filedOwnReturn := true},
                   household := {p.household with separateReturn := true}}
  {founders with taxpayer := .individual a}

/-- §1202(b) for the 2025 calendar year. Both variations have the same
    lot, prior use and gross gain. 20,000 units represent one dollar. -/
def excluded (s : Year) : Option Nat :=
  match run (.sale s) with
  | .ordinary (.exclusion a) => some a.excluded200ths
  | _ => none

theorem issuer_limit_by_filing :
    excluded founders = some (9400000 * 20000) ∧
    excluded filingApart = some (4400000 * 20000) := by decide +kernel

/-- P.L. 119-21 §70431(c). Test a newly formed domestic C corporation
    through December 31 with necessary working capital and no purchases. -/
def julyIssue (day cents : Nat) :=
  let d : California.Date := ⟨2025,7,day⟩
  let last : California.Date := ⟨2025,12,31⟩
  let q := CheckFederalIssuer.founderIssue
  let issuer := {q.corporation with date := d, immediatelyAfter := [⟨[],cents,0,0,0⟩]}
  let period : CheckFederalIssuer.Period :=
    ⟨last,.domesticC,false,d,[(.reasonablyNecessaryWorkingCapital,cents)],[],0⟩
  run (.issue {q with corporation := issuer, periods := [period]} last)

theorem issue_date_and_open_redemption_period :
    julyIssue 4 5000000000 = .special (.issueReview 5000000000 20270704 true) ∧
    julyIssue 4 5000000001 = .special (.issueReview 5000000000 20270704 false) ∧
    julyIssue 5 5000000001 = .special (.issueReview 7500000000 20270705 true) ∧
    julyIssue 5 7500000000 = .special (.issueReview 7500000000 20270705 true) ∧
    julyIssue 5 7500000001 = .special (.issueReview 7500000000 20270705 false) := by decide +kernel
end Stock

open CheckWorksheetEducation in
/-- 2025 Form 2555 and Pub. 970 worksheet 4-1. Start with the IRS
    self-employment example ($150,000 receipts). Assume 365 days,
    $25,800 qualified housing costs, $92,065 taxable interest and two
    eligible spouses. Hold the filed loan deduction fixed when comparing
    the two readings of §151 in hundredths of a cent. -/
theorem foreign_income_and_housing :
    let line44 : Nat := (130000 * (50000 + 7065) + 75000) / 150000
    let line45 := 130000 - line44
    let line50 : Nat := min (25800 - 20800) (150000 - 130000)
    let total : Nat := 92065 + 150000 - 50000 - line45
    let before := total - 7065 - line50
    let i : CheckFederalSenior.Income := ⟨100 * total, 100 * (7065 + line50 + 1250), 0, 0, 0⟩
    let gross := i.from2555 (100 * line45) (100 * line44)
    let printed := CheckFederalSenior.scheduleMagi i (100 * line45) (100 * line50)
    (line44, line45, line50, before) = (49456, 80544, 5000, 99456) ∧
    run (joint (before + line45 + line50)) = .ordinary 1250 ∧
    run (joint (before + line45)) = .ordinary 1667 ∧
    run (joint (before + 130000)) = .ordinary 0 ∧
    printed = 18375000 ∧ CheckFederalSenior.modified gross = 22820600 ∧
    2 * CheckWorksheetSchedule1A.line35 true printed = 79500000 ∧
    (CheckFederalSenior.compute CheckFederalSenior.couple gross).enhancedHundredthsOfCent = 26152800 :=
  by decide +kernel

open CheckStateIncome in
/-- RTC §17041(i), 540NR lines 32–38. The California share of the loss
    year is $5,000. The full return sets the effective tax rate at .0381. -/
theorem part_year_loss :
    let bill (n : Nat) := run false {split with
      apportionedIncome := some ⟨some 50000,27000,3000,[⟨n,2000,3000⟩]⟩}
    bill 12000 = .ordinary ⟨125000,4768,75000,12500,62500,2381,5000⟩ ∧
    bill 4999 = .ordinary ⟨125000,4768,75001,12500,62501,2381,5000⟩ ∧
    bill 0 = .ordinary ⟨125000,4768,80000,13333,66667,2540,5333⟩ := by decide +kernel

section IRA
open RetirementLaw CheckFederalCaliforniaSavings

/-- RTC §17507(b) identifies the former provisions and the years in
    which a disallowed IRA deduction could generate additional basis. -/
def oldIRA (c : ContributionCost) : Nat :=
  if c.plan = .ira ∧ 1982 ≤ c.year ∧ c.year < 1987 ∧
      c.disallowedBy ∈ [Former.ira17272a, .ira17272e, .ira17272g]
  then c.amountDisallowed else 0

/-- FTB Pub. 1005, worksheet I, part B, lines 1–4. Given the same
    distribution and remaining state-only basis, the historical rule
    and the allocation in §17085(b) both consume the smaller amount. -/
theorem worksheetI (p : Unreturned) (x : Draw)
    (h : p.onePlanAndExtraOnly = true)
    (hp : p.priorReductions ≤ (p.lots.map oldIRA).sum)
    (h1 : x.federalInclusion = p.federallyIncludible)
    (h2 : x.remaining17501Through17551 = (p.lots.map oldIRA).sum - p.priorReductions) :
    let used := min x.federalInclusion x.remaining17501Through17551
    let answer : Pension.Recovery :=
      ⟨x.federalInclusion - used, used, x.remaining17501Through17551 - used⟩
    extraBalance .ira p = some answer ∧ (draw x).allocation = answer := by
  have hc : basisIncrement .ira = oldIRA := by
    funext c
    simp [basisIncrement, before1987, oldIRA]
    grind
  simp [extraBalance, originalCost, h, hc, hp, draw, Pension.recover, h1, h2]
  omega

-- Use subdivision (a) as a representative of the three eligible grounds.
def contribution (y n : Nat) : ContributionCost := ⟨.ira, y, .ira17272a, n⟩

/-- FTB Pub. 1005, p. 8. Only the disallowed amounts in the specified
    years enter the lots. The federal $200 in example 2 has already been
    recovered and is excluded from the federal taxable input of $800. -/
theorem basis_exhausted : extraBalance .ira
    ⟨[contribution 1982 500, contribution 1983 500], 800, 700, true⟩
    = some ⟨500, 300, 0⟩ := by decide +kernel

theorem basis_remaining : extraBalance .ira
    ⟨[contribution 1984 2000, contribution 1985 2000, contribution 1986 2000], 800, 0, true⟩
    = some ⟨0, 800, 5200⟩ := by decide +kernel
end IRA

/-- P.L. 119-108 §2. One hypothetical major disaster declared under
    §401 of the Stafford Act for the specified area. No personal casualty
    gains or prior-year election. Compute the federal standard-deduction
    return and the casualty component if the couple itemizes in California. -/
theorem november_disaster :
    let fire := {DamageLaw.majorLoss with
      day := ⟨2025,11,2⟩, federalAttribution := .stafford401MajorInArea ⟨2025,11,1⟩}
    let q : DamageLaw.YearNet := ⟨[fire],0,199000⟩
    let us := DamageLaw.thisUnit false q
    let ca := DamageLaw.thisUnit true q
    let x := CheckFederalStandard.disaster
    let bill := CheckFederalStandard.assess {x with
      deductions := {x.deductions with qualifiedNetDisaster165h6BCents := 100 * us.usableEitherElection}}
    CheckLosses.answer .federal (.personal q) = .ordinary (.personal us) ∧
    CheckLosses.answer .stateDisasters (.personal q) = .ordinary (.personal ca) ∧
    us.usableEitherElection = 72500 ∧ us.additionalIfItemizing = 0 ∧
    ca.usableEitherElection = 0 ∧ ca.additionalIfItemizing = 41000 ∧
    bill.deductsItems = false ∧ bill.standardCents = 3630000 ∧
    bill.signedTaxableHundredths = 84200 * 10000 := by decide +kernel

#print axioms issuer_limit_by_filing
#print axioms issue_date_and_open_redemption_period
#print axioms foreign_income_and_housing
#print axioms part_year_loss
#print axioms worksheetI
#print axioms basis_exhausted
#print axioms basis_remaining
#print axioms november_disaster

end TaxLaw.IncomeAmounts
