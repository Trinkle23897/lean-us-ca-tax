import TaxLaw.MarketEntries
import TaxLaw.FamilyCoverage
import TaxLaw.CoverageLetters
import TaxLaw.ElectionContinuityForS

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (Resolution resolve permits prescribed_effect)
structure PublishedCoverage where
  county : Nat
  bracket : Nat
  povertyPercent : Nat
  paid : Nat
  assessed : Nat
  appliedExemptions : Nat
  agencyPenalty : Nat
  subsidy : Nat
  settlement : Int
  deriving Repr, DecidableEq, ToJson, FromJson

structure CoverageCharge where
  adults : Nat
  children : Nat
  flat : Nat
  incomeScale : Nat
  annualScale : Nat
  bronze : Nat
  deriving Repr, DecidableEq, ToJson, FromJson

def coverageBand (p : Nat) :=
  if p ≤ 138 then 0 else if p ≤ 266 then 1 else if p ≤ 400 then 2 else 3

def onCoverageMonth (r : Mandated.Effects) (m : Nat) : CoverageCharge :=
  let people := r.gapsBeforeHouseholdExemption.filter (fun t => t.penaltyMonths.contains m)
  let adults := (people.filter (fun c => decide (c.firstAdult ≤ m))).length
  let child := people.length-adults
  let flat := min 2850 (950*adults+475*child)
  let pct := (r.householdIncomeDollars.toNat-r.grossLimit+20)/40
  ⟨adults,child,flat,pct,if people.isEmpty || r.householdsIncomeExemption then 0 else max flat pct,
   377*min 5 people.length⟩

structure CombinedCoverage where
  member : Nat := 0
  month : Nat := 1
  reported3803Lines1bAnd4 : List (Nat × Nat) := []
  otherCoverageProvider : Bool := false
  reportYear : Nat := 2026
  published : List PublishedCoverage := []
  county : Option Nat := none
  bracket : Option Nat := none
  povertyBand : Option Nat := none
  household : Option Mandated.Coverage := none
  report : Option Mandated.ReportFacts := none
  deriving Repr, FromJson, ToJson

structure SharedPenaltyResult where
  family : Option Mandated.Effects
  jointLiability : Bool
  dependentHousehold : Bool
  premium : Option Nat
  unaffordable : Option Bool
  months : List CoverageCharge
  selected : Option CoverageCharge
  person : Option Mandated.PersonalGap
  notice : Option Mandated.Notices
  payment : Nat
  paying : Nat
  assessed : Nat
  bands : List Nat
  exemptions : Nat
  providerCount : Nat
  providerAmount : Nat
  assisted : Nat
  subsidies : Nat
  adjusted : Int
  deriving Repr, DecidableEq, ToJson

def fileHealthMandate (x : CombinedCoverage) : SharedPenaltyResult :=
  let added := (x.reported3803Lines1bAnd4.map fun p => if p.2 > 1350 then p.1+min p.2 2700 else 0).sum
  let family := x.household.bind fun h =>
     (Mandated.includeCoverage {h with
        nonConstitutionallyExemptInterestAnd911AddBack := h.nonConstitutionallyExemptInterestAnd911AddBack+added}).toOption
  let stats := x.published.filter fun t => x.county.all (· == t.county) &&
     x.bracket.all (· == t.bracket) && x.povertyBand.all (· == coverageBand t.povertyPercent)
  let paid := stats.filter (fun t => decide (t.paid > 0))
  let months := (family.map fun q => (List.range 12).map fun k => onCoverageMonth q (k+1)).getD []
  let premium := x.household.bind fun h => do
    guard (x.month > 0 && x.month ≤ 12)
    let p ← h.membersHeadSpouseThenDependents[x.member]?
    let m ← p.facts[x.month-1]?
    m.requiredAnnualPremiumNetAssistance
  let notice := x.report.bind fun a => (Mandated.notify (if x.otherCoverageProvider
     then { a with responsible := .carrier, carrierFiledForEmployer := false } else a)).toOption
  { family := family
    jointLiability := x.household.any (fun h => h.beforeOtherCharges.base.household.filing == .mfj)
    dependentHousehold := x.household.any (fun h => !h.beforeOtherCharges.base.household.dependents.isEmpty)
    premium := premium
    unaffordable := premium.bind (fun p => family.map (fun q => Mandated.unaffordable (q.householdIncomeDollars+Int.ofNat ((x.household.map Mandated.Coverage.salaryReductionExcludedFromIncome).getD 0)).toNat p))
    months := months
    selected := if x.month == 0 then none else months[x.month-1]?
    person := family.bind (fun h => h.gapsBeforeHouseholdExemption[x.member]?)
    notice := notice
    payment := (paid.map PublishedCoverage.paid).sum
    paying := paid.length
    assessed := (stats.map PublishedCoverage.assessed).sum
    bands := (List.range 4).map fun k => (paid.filter fun t => coverageBand t.povertyPercent == k).length
    exemptions := (stats.map PublishedCoverage.appliedExemptions).sum
    providerCount := (stats.filter fun t => decide (t.agencyPenalty > 0)).length
    providerAmount := (stats.map PublishedCoverage.agencyPenalty).sum
    assisted := (stats.filter fun t => decide (t.subsidy > 0)).length
    subsidies := (stats.map PublishedCoverage.subsidy).sum
    adjusted := (stats.map PublishedCoverage.settlement).sum }

def applyFileHealthMandate (x : CombinedCoverage) := some (fileHealthMandate x)
def winterInsurance (monthsBefore : Nat) : CombinedCoverage :=
   { household := some (Mandated.alone [1,2,10] monthsBefore none),
     report := some (Mandated.provider true false true) }

theorem coverage_affordability_and_filer :
   Mandated.unaffordable 100000 7280 = false ∧ Mandated.unaffordable 100000 7281 = true ∧
   ((fileHealthMandate (winterInsurance 1)).notice.map Mandated.Notices.caPotentialAgencyFilingPenalty) = some 2150 :=
   by decide +kernel

def healthPlan61000Rows (x : CombinedCoverage) : TradeRows :=
  let v := fileHealthMandate x
  let ok (b : Bool) := traceIf b "Applicable"
  let num (t : Option Nat) := countIf t.isSome (t.getD 0)
  let reporter (k : Mandated.Filer) := ok (!x.otherCoverageProvider && x.report.any fun r => r.responsible == k)

  [[cashProjection v.family (fun z => z.householdIncomeDollars)],
   [ok x.report.isSome],
   [reporter .carrier],
   [reporter .employerSponsor],
   [reporter .department],
   [reporter .exchange],
   [ok x.otherCoverageProvider],
   [num (x.household.map (fun z => z.beforeOtherCharges.base.household.dependents.length))],
   [cashProjection v.family (fun z => z.householdIncomeDollars)],
   [num (x.household.map (fun z => z.membersHeadSpouseThenDependents.length))],
   [ok x.household.isSome],
   [ok v.jointLiability],
   [num (x.household.map (fun z => z.beforeOtherCharges.base.household.dependents.length))],
   [ok x.household.isSome],
   [ok v.jointLiability],
   [num (x.household.map (fun z => z.beforeOtherCharges.base.household.dependents.length))],
   [reporter .exchange],
   [num (x.household.map (fun z => z.membersHeadSpouseThenDependents.length))],
   [cashProjection v.family (fun z => z.householdIncomeDollars)],
   [cashProjection x.household (fun z => z.nonConstitutionallyExemptInterestAnd911AddBack)],
   [cashProjection x.household (fun z => z.nonConstitutionallyExemptInterestAnd911AddBack)],
   [checkIf x.household.isSome "Use net required premium after all applicable premium assistance"],
   [checkIf x.household.isSome "Use net required premium after all applicable premium assistance"],
   [ok x.household.isSome],
   [ok x.household.isSome],
   [num (x.household.map (fun z => z.beforeOtherCharges.base.household.dependents.length))],
   [ok v.jointLiability],
   [num (x.household.map (fun z => z.beforeOtherCharges.base.household.dependents.length))]]

def healthPlan61005Rows (x : CombinedCoverage) : TradeRows :=
  let v := fileHealthMandate x
  let ok (b : Bool) := traceIf b "Applicable"
  let day (t : Option California.Date) := dateIf t.isSome (t.getD ⟨2025,1,1⟩)

  List.flatten
    [List.replicate 4 [ok (v.notice.any (fun z => z.caMustReport))],
     [[day (v.notice.bind Mandated.Notices.caNominalAgencyBy), day (v.notice.bind Mandated.Notices.caFTBAutomaticExtensionTo)],
      [ok (x.report.any (fun z => z.carrierFiledForEmployer))]],
     List.replicate 6 [checkIf x.report.isSome "Identify covered persons and dates or supply the 2017 section 6055 equivalent"],
     [[day (v.notice.bind Mandated.Notices.caNominalStatementBy)]],
     List.replicate 3 [ok (v.notice.any (fun z => z.caStillMustProvideWrittenStatement))],
     [[ok (x.report.any (fun z => z.equivalentWrittenStatementUnder2017VersionSupplied))],
      [traceIf x.report.isSome "Government designates responsible officer and may contract for performance"],
      [traceIf x.report.isSome "Government designates responsible officer and may contract for performance"],
      [cashProjection v.notice (fun z => z.caPotentialAgencyFilingPenalty)]]]

def healthPlan61010Rows (x : CombinedCoverage) : TradeRows :=
  let v := fileHealthMandate x
  let ok (b : Bool) := traceIf b "Applicable"

  [[cashProjection v.family (fun z => z.ca3853Mandate)],
   [cashProjection v.family (fun z => z.ca3853Mandate)],
   [ok v.dependentHousehold],
   [ok v.jointLiability]]

def healthPlan61015Rows (x : CombinedCoverage) : TradeRows :=
  let v := fileHealthMandate x
  let val (b : Bool) (n : Nat) := valueIf b n

  List.flatten
    [[[cashProjection v.family (fun z => z.ca3853Mandate)],
      [ratioIf x.household.isSome ((v.months.map CoverageCharge.annualScale).sum : Nat) 12],
      [cashProjection v.family (fun z => z.bronzeMaximumHere)],
      [ratioIf x.household.isSome ((v.months.map CoverageCharge.annualScale).sum : Nat) 12],
      [cashProjection v.selected (fun z => z.flat)],
      [cashProjection v.selected (fun z => z.flat)],
      [val x.household.isSome 2850],
      [cashProjection v.selected (fun z => z.incomeScale)],
      [val x.household.isSome 950],
      [val x.household.isSome 950],
      [val x.household.isSome 475],
      [cashProjection v.selected (fun z => z.bronze)]],
     List.replicate 4 [val x.household.isSome 950],
     [[dateIf x.household.isSome ⟨2025,8,1⟩],
      [cashProjection v.family (fun z => z.usMandate)]]]

def healthPlan61020Rows (x : CombinedCoverage) : TradeRows :=
  let v := fileHealthMandate x
  let ok (b : Bool) := traceIf b "Applicable"

  List.flatten
    [[[ok (v.family.any (fun z => z.householdsIncomeExemption))],
      [ok (v.unaffordable.any (fun z => z))],
      [cashProjection x.household (fun z => z.salaryReductionExcludedFromIncome)]],
     List.replicate 4 [cashProjection v.premium (fun z => z)],
     [[ratioIf x.household.isSome 728 10000],
      [ok (v.family.any (fun z => z.householdsIncomeExemption))],
      [ok (x.household.any (fun r => v.family.any (fun u => r.ownOrJointGrossForChart < u.grossLimit)))]]]

def healthPlan61023Rows (x : CombinedCoverage) : TradeRows :=
  let v := fileHealthMandate x
  let num (t : Option Nat) := countIf t.isSome (t.getD 0)
  let span := v.person.bind Mandated.PersonalGap.firstGapMonthsExempted
  let person := x.household.bind (fun t => t.membersHeadSpouseThenDependents[x.member]?)

  [[num (span.map Prod.fst), num (span.map Prod.snd)],
   [num (person.map Mandated.Spent.monthsFromPriorYearAtJanuary)],
   [num (v.person.map (fun z => z.penaltyMonths.length))],
   [num (v.person.map (fun z => z.penaltyMonths.length))],
   [checkIf x.household.isSome "Confirm prior-year breaks and first qualifying short gap"]]

def healthPlan61025Rows (x : CombinedCoverage) : TradeRows :=
  let v := fileHealthMandate x
  let due := v.family.any (fun r => decide (r.ca3853Mandate > 0))

  [[cashProjection v.family (fun z => z.ca3853Mandate)],
   [cashProjection v.family (fun z => z.ca3853Mandate)],
   [traceIf due "Late payment exempt from criminal prosecution and penalties"],
   [traceIf due "Exclude recording of a lien on or levy of real property for this penalty"],
   [traceIf due "Exclude collection under article 1 of chapter 5 of Part 10.2"],
   [cashProjection v.family (fun z => z.ca3853Mandate)]]

def healthPlan61030Rows (x : CombinedCoverage) : TradeRows :=
  let ok (b : Bool) := traceIf b "Applicable"

  [[traceIf x.household.isSome "FTB may issue implementing rules with Exchange"],
   [traceIf x.household.isSome "Use consistent 2017-12-15 section 5000A regulations"],
   [ok (x.reportYear < 2022)]]

def healthPlan61045Rows (x : CombinedCoverage) : TradeRows :=
  let v := fileHealthMandate x
  let val (b : Bool) (n : Nat) := valueIf b n
  let published := decide (x.reportYear ≥ 2022)

  [[traceIf published "Publish annual statistics on FTB website"],
   [countIf published v.paying, ratioIf (v.paying > 0) v.payment v.paying],
   [countIf published v.paying],
   [val published v.payment],
   [countIf published v.exemptions],
   [countIf published v.providerCount, val published v.providerAmount]]

def healthPlan61050Rows (x : CombinedCoverage) : TradeRows :=
  let v := fileHealthMandate x
  let val (b : Bool) (n : Nat) := valueIf b n
  let published := decide (x.reportYear ≥ 2022)

  [[dateIf published ⟨x.reportYear,3,1⟩],
   [countIf published v.paying],
   [val published v.assessed],
   [val published v.assessed],
   [countIf published v.exemptions],
   [countIf published v.paying],
   [countIf published (v.bands[0]?.getD 0)],
   [countIf published (v.bands[1]?.getD 0)],
   [countIf published (v.bands[2]?.getD 0)],
   [countIf published (v.bands[3]?.getD 0)],
   [countIf published v.assisted, val published v.subsidies, valueIf published v.adjusted],
   [traceIf published "Submit under Government Code section 9795"]]

def stateMandateReviewCalcRule (k : String) (x : CombinedCoverage) : Option (Resolution SharedPenaltyResult) := do
  guard (["CA:61000@RTC61000.20193842","CA:61005@RTC61005.20193842","CA:61010@RTC61010.20193842","CA:61015@RTC61015.2020817","CA:61020@RTC61020.2020818","CA:61023@RTC61023.20193842","CA:61025@RTC61025.20193842","CA:61030@RTC61030.2020819","CA:61045@RTC61045.20193842","CA:61050@RTC61050.20198011"].contains k)
  let r ← applyFileHealthMandate x
  return .onlyWhen true r r

theorem stateMandateReviewCalc_exact (k : String) (x : CombinedCoverage) (r : SharedPenaltyResult) :
    resolve (stateMandateReviewCalcRule k) x = some r ↔ permits (stateMandateReviewCalcRule k) x r :=
  prescribed_effect _ _ _

inductive StateMandateReviewQuestion where
  | healthPlan61000 (facts : CombinedCoverage)
  | healthPlan61005 (facts : CombinedCoverage)
  | healthPlan61010 (facts : CombinedCoverage)
  | healthPlan61015 (facts : CombinedCoverage)
  | healthPlan61020 (facts : CombinedCoverage)
  | healthPlan61023 (facts : CombinedCoverage)
  | healthPlan61025 (facts : CombinedCoverage)
  | healthPlan61030 (facts : CombinedCoverage)
  | healthPlan61045 (facts : CombinedCoverage)
  | healthPlan61050 (facts : CombinedCoverage)
  deriving Repr, ToJson, FromJson

def stateMandateReviewPlan : StateMandateReviewQuestion → Plan TradeEffect
  | .healthPlan61000 x => ⟨"CA:61000@RTC61000.20193842",healthPlan61000Rows x⟩
  | .healthPlan61005 x => ⟨"CA:61005@RTC61005.20193842",healthPlan61005Rows x⟩
  | .healthPlan61010 x => ⟨"CA:61010@RTC61010.20193842",healthPlan61010Rows x⟩
  | .healthPlan61015 x => ⟨"CA:61015@RTC61015.2020817",healthPlan61015Rows x⟩
  | .healthPlan61020 x => ⟨"CA:61020@RTC61020.2020818",healthPlan61020Rows x⟩
  | .healthPlan61023 x => ⟨"CA:61023@RTC61023.20193842",healthPlan61023Rows x⟩
  | .healthPlan61025 x => ⟨"CA:61025@RTC61025.20193842",healthPlan61025Rows x⟩
  | .healthPlan61030 x => ⟨"CA:61030@RTC61030.2020819",healthPlan61030Rows x⟩
  | .healthPlan61045 x => ⟨"CA:61045@RTC61045.20193842",healthPlan61045Rows x⟩
  | .healthPlan61050 x => ⟨"CA:61050@RTC61050.20198011",healthPlan61050Rows x⟩

abbrev stateMandateReviewRule := readPlan stateMandateReviewPlan
theorem stateMandateReview_cases (k : String) (x : StateMandateReviewQuestion) (v : Judgments TradeEffect) :
    resolve (stateMandateReviewRule k) x = some v ↔ permits (stateMandateReviewRule k) x v :=
  prescribed_effect _ _ _

end TaxLaw.BusinessCreditsLaw
