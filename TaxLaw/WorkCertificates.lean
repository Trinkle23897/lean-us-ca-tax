import TaxLaw.EmployerDuties
import TaxLaw.RequestedWithholding

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw
open California (Date)

structure W4Entitlement where
  married : Bool := false
  legallySeparatedOrEitherNonresidentDuringYear : Bool := false
  spouseDiedOn : Option Date := none
  expectsSurvivingSpouse : Bool := false
  dependentOfAnother : Bool := false
  spouseEarnsWages : Bool := false
  eligibleSpouseAllowanceNotClaimed : Bool := false
  individualsFor24AfterDisallowances : Nat := 0
  estimatedItemizedAnd199A : Nat := 0
  estimatedCredits : Nat := 0
  additionalReductions : Nat := 0
  standardDeduction : Nat := 15750
  multipleEmployers : Bool := false
  duplicatesAnotherClaim : Bool := false
  requestedNewAllowanceWithinEntitlement : Bool := false
  deriving Repr, ToJson, FromJson

def mayClaimMarried (q : W4Entitlement) (day : Date) :=
  !q.legallySeparatedOrEitherNonresidentDuringYear &&
  (q.married || q.spouseDiedOn.any (fun d => d.valid && d.stamp ≤ day.stamp &&
    (d.year == day.year || (d.year+2 ≥ day.year && q.expectsSurvivingSpouse))))

/-- Dates refer to the period end (or an unperiodized payday),
    furnishing and any express provision for early effect. Previous
    means a valid certificate, including exemption renewals. -/
structure NewW4 where
  previous : Option WageW4 := none
  signed : Bool := false
  newClaim : WageW4 := {}
  furnished : Date := ⟨2025,1,1⟩
  periodEnd : Date := ⟨2025,1,1⟩
  employmentBegins : Date := ⟨2025,1,1⟩
  employerEarlyEffective : Option Date := none
  excessAllowanceSince : Option Date := none
  nextYearChange : Bool := false
  facts : W4Entitlement := {}
  deriving Repr, ToJson, FromJson

def usualW4Date (x : NewW4) : Date :=
  if x.previous.isSome then California.Statute.plusDays 30 x.furnished else x.furnished

def effectiveClaim (p : Date) (x : NewW4) : Option (Bool × WageW4) := do
  let q := x.facts
  let first := usualW4Date x
  guard (p.valid && x.periodEnd.valid && x.furnished.valid && first.valid &&
    x.employmentBegins.valid && x.employmentBegins.stamp ≤ p.stamp &&
    x.previous.all coherentW4 && x.excessAllowanceSince.all Date.valid &&
    q.spouseDiedOn.all Date.valid &&
    x.employerEarlyEffective.all (fun d =>
      d.valid && d.stamp ≥ x.furnished.stamp && d.stamp < first.stamp))
  let allowed := x.signed && coherentW4 x.newClaim && q.requestedNewAllowanceWithinEntitlement &&
    !q.duplicatesAnotherClaim && (x.newClaim.status != .married || mayClaimMarried q x.furnished)
  let early := x.employerEarlyEffective.any (·.stamp ≤ p.stamp)
  let now := allowed && p.stamp ≥ x.furnished.stamp && (early || x.periodEnd.stamp ≥ first.stamp) &&
    (!x.nextYearChange || p.year > x.furnished.year)
  return (now,if now then x.newClaim else x.previous.getD {})

def wageCertificateRows (input : Option NewW4) (p : Date) (applied : WageW4) : CreditRows :=
  let x := input.getD {}
  let q := x.facts
  let here := input.isSome
  let accepted := here && (effectiveClaim p x).any Prod.fst
  let married := here && mayClaimMarried q x.furnished
  let last := x.excessAllowanceSince.map (California.Statute.plusDays 10)
  let change := here && x.previous.isSome
  [[note here "Determine employee entitlement at beginning of day"],
   [note q.dependentOfAnother "Another taxpayer may claim §151 deduction"],
   [note (married && q.eligibleSpouseAllowanceNotClaimed) "Include spouse allowance free of overlap"],
   [countWhen here q.individualsFor24AfterDisallowances],
   [money (here && !q.duplicatesAnotherClaim) (q.estimatedItemizedAnd199A+q.additionalReductions)],
   [fractional here q.standardDeduction (if married && q.spouseEarnsWages then 2 else 1)],
   [note q.multipleEmployers "Coordinate multiple certificates"],
   [requireReview (here && (!x.signed || !q.requestedNewAllowanceWithinEntitlement ||
       (!change && x.furnished.stamp > x.employmentBegins.stamp))) "Verify timely signed claim within entitlement"],
   [clause last.isSome False (.date (last.getD x.furnished)),
    requireReview (last.any (·.stamp < x.furnished.stamp)) "Ten-day reduction deadline passed",
    note (here && last.isNone) "An increase within entitlement is elective"],
   [note x.nextYearChange "File next-year certificate in prescribed cases"],
   [clause (accepted && !change) False (.date x.furnished)],
   [clause change False (.date (usualW4Date x))],
   [clause (accepted && x.employerEarlyEffective.isSome) False (.date (x.employerEarlyEffective.getD x.furnished))],
   [note (x.nextYearChange && p.year == x.furnished.year) "No effect until next calendar year"],
   [note (change && !accepted) "Continue prior certificate"],
   [note accepted "Apply prescribed certificate form and disclosures"],
   [countWhen applied.nraAmountRequired 1],
   [requireReview q.duplicatesAnotherClaim "Eliminate allowances claimed on another certificate"]]

def familyAllowanceRows (input : Option NewW4) (applied : WageW4) : CreditRows :=
  let x := input.getD {}
  let q := x.facts
  let furnished := input.isSome
  let married := furnished && mayClaimMarried q x.furnished
  let exempt := applied.noTaxLastAndThisYear
  [[note (applied.status == .single) "Single table by default",
    note (applied.status == .married) "Current certificate indicates married filing jointly",
    note (applied.status == .household) "Apply head-of-household certificate table"],
   [requireReview (furnished && x.newClaim.status == .married && !married) "Verify marital status on furnishing date"],
   [note married "Meets married status test"],
   [note q.legallySeparatedOrEitherNonresidentDuringYear "Unmarried under statutory separation and nonresidency rules"],
   [note (married && q.spouseDiedOn.isSome) "Spouse death year or qualifying surviving spouse in following two years"],
   [money true applied.deductions,money true applied.credits],
   [money furnished q.estimatedItemizedAnd199A],
   [money furnished q.estimatedCredits],
   [money furnished q.additionalReductions],
   [note exempt "No ordinary wage withholding under current exemption certificate"],
   [note exempt "No preceding-year income tax liability"],
   [note exempt "No expected current-year income tax liability"],
   [note exempt "Check annual renewal, payroll timing and mandatory supplemental rates"]]

def replaceW4 (early nextYear : Bool) : NewW4 :=
  {previous := some {},signed := true,newClaim := {extraCents := 3300},
   furnished := ⟨2025,9,1⟩,periodEnd := ⟨2025,9,30⟩,nextYearChange := nextYear,
   employerEarlyEffective := if early then some ⟨2025,9,30⟩ else none,
   facts := {requestedNewAllowanceWithinEntitlement := true}}

theorem certificate_not_early_across_year :
    let payday := fun (x : NewW4) => (effectiveClaim ⟨2025,9,30⟩ x).map (·.2.extraCents)
    payday (replaceW4 false false) = some 0 ∧ payday (replaceW4 true false) = some 3300 ∧
    payday (replaceW4 true true) = some 0 ∧
    (effectiveClaim ⟨2025,10,1⟩ {replaceW4 false false with periodEnd := ⟨2025,10,1⟩}).map
      (·.2.extraCents) = some 3300 :=
  by decide +kernel

end TaxLaw.BusinessCreditsLaw
