import TaxLaw.MarketEntries
import TaxLaw.PayrollCollections

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw

/-- One homogeneous part of one payment in 2025. Split partial exemptions
    before classifying. Thresholds use the calendar-year totals, not a single check. -/
inductive WorkSite where
  | ordinary | privateHome | otherNonbusiness
  | cultivation | operatorMajorityOnFarm | commodityGinningWater
  | handling (producedBP : Nat) (nonCoopGroupSize : Option Nat) (commercialOrAfterTerminal : Bool)
  | farmNonbusiness
  deriving Repr, ToJson, FromJson, BEq

def farmService : WorkSite → Bool
  | .cultivation | .operatorMajorityOnFarm | .commodityGinningWater | .farmNonbusiness => true
  | .handling share none commercial => !commercial && share > 5000 && share ≤ 10000
  | .handling share (some n) commercial => !commercial && share == 10000 && 0 < n && n ≤ 20
  | _ => false

inductive PaySource3121 where
  | regular
  | disability (directToFamily : Bool) (workersComp : Bool)
  | medical | deathBenefit (taxableGroupTerm : Bool)
  | qualifiedTrust (forTrustServices : Bool)
  | qualifiedAnnuity | sep (section408k6 : Bool) | taxSheltered (salaryReduction : Bool)
  | governmentDeferral (section83or402or403or457 : Bool) (annuity403b : Bool) (thrift : Bool)
  | welfarePensionCOLA | cafeteria (otherwiseExcluded : Bool) (noConstructiveWagesExpected : Bool)
  | simplePlan (salaryReduction : Bool) | eligible457e11
  | employerPaidEmployeeTax (federalFica : Bool)
  | moving217 | tips (cashTipsForMonth : Nat)
  | terminationDeathOrDisability (otherwisePayable : Bool)
  | survivor (deathYear : Nat) | continuingDisability223 (startYear : Nat) (workedDuringPeriod : Bool)
  | benefits127to134 | mealsOrLodging119 | fringes74to132 | fishing7873
  | optionTransfer421 | optionDisposition421 | benefit139B | servingJudge371
  | contribution401k | salaryPickup414h
  | nonqualifiedDeferral (servicesYear : Nat) (riskEndedYear : Nat)
      (special280Gor4985 : Bool) (alreadyCountedOrRelatedIncome : Bool)
  deriving Repr, BEq, ToJson, FromJson

structure FicaPay where
  cents : Nat
  source : PaySource3121 := .regular
  site : WorkSite := .ordinary
  inCash : Bool := true
  -- Supply the total after authorized per-payment rounding, when applicable.
  siteCashForYear : Nat := 0
  privateHomeRoundedPerReg : Bool := false
  agricultureExpenditureCents : Nat := 0
  customaryPieceRateHarvesterCommuting : Bool := false
  priorFarmWeeks : Nat := 0
  eligible501or521AnnualPay : Option Nat := none
  employeeClassPlan : Bool := false
  monthsSinceLastWork : Nat := 0
  deriving Repr, ToJson, FromJson

def annualSiteCash (x : FicaPay) : Nat :=
  if x.site == .privateHome && x.privateHomeRoundedPerReg then
    max x.siteCashForYear (if x.inCash then 100*Payroll.dollars x.cents else 0)
  else max x.siteCashForYear (if x.inCash then x.cents else 0)

def farmGroupTest (x : FicaPay) : Bool :=
  x.agricultureExpenditureCents ≥ 250000 &&
    !(x.customaryPieceRateHarvesterCommuting && x.priorFarmWeeks < 13)

/-- The first component factually selects the numbered paragraphs and
    the second says whether that ground excludes the payment. -/
def payCode3121 (x : FicaPay) : List Nat × Bool :=
  match x.source with
  | .regular => ([], false)
  | .disability direct law => ([2,3], x.employeeClassPlan && (!direct || law))
  | .medical => ([2,4], x.employeeClassPlan)
  | .deathBenefit taxable => ([2,5], x.employeeClassPlan && !taxable)
  | .qualifiedTrust services => ([8,9], !services)
  | .qualifiedAnnuity => ([8,10], true)
  | .sep elective => ([8,11], !elective)
  | .taxSheltered elective => ([8,12], !elective)
  | .governmentDeferral taxable annuity tsp => ([8,13,288], !(taxable || annuity || tsp))
  | .welfarePensionCOLA => ([8,14], true)
  | .cafeteria excluded noWages => ([8,15], excluded && noWages)
  | .simplePlan elective => ([8,16], !elective)
  | .eligible457e11 => ([8,17], true)
  | .employerPaidEmployeeTax fica =>
    ([18,if fica then 19 else 20,21], x.site == .privateHome || farmService x.site)
  | .moving217 => ([32], true)
  | .tips total => if x.inCash then ([34], max total x.cents < 2000) else ([33], true)
  | .terminationDeathOrDisability otherwisePayable =>
    ([35,36,37,38], x.employeeClassPlan && !otherwisePayable)
  | .survivor year => ([39], year < 2025)
  | .continuingDisability223 year worked => ([40], year < 2025 && !worked)
  | .benefits127to134 => ([43], true)
  | .mealsOrLodging119 => ([44], true)
  | .fringes74to132 => ([45], true)
  | .fishing7873 => ([46], true)
  | .optionTransfer421 => ([47,48], true)
  | .optionDisposition421 => ([47,49], true)
  | .benefit139B => ([50], true)
  | .servingJudge371 => ([180], true)
  | .contribution401k | .salaryPickup414h => ([],false)
  | .nonqualifiedDeferral services risk special previous =>
    ([282,283,284,286,287], !special && (previous || max services risk != 2025))

def laterSickPay (x : FicaPay) : Bool :=
  match x.source with
  | .disability .. | .medical => x.monthsSinceLastWork > 6
  | _ => false

def smallSiteExempt (x : FicaPay) : Bool :=
  let paid := annualSiteCash x
  if x.site == .privateHome then !x.inCash || paid < 280000
  else if x.site == .otherNonbusiness then !x.inCash || paid < 10000
  else farmService x.site && (!x.inCash || (paid < 15000 && !farmGroupTest x))

def alwaysFica (s : PaySource3121) := s == .salaryPickup414h || s == .contribution401k
def smallExemptEmployer (x : FicaPay) :=
  x.eligible501or521AnnualPay.any (fun n => max x.cents n < 10000)

def remuneration3121 (x : FicaPay) (statutoryHomeWorker : Bool) : Nat :=
  if alwaysFica x.source then x.cents
  else if (payCode3121 x).2 || laterSickPay x || smallSiteExempt x ||
     (statutoryHomeWorker && annualSiteCash x < 10000) || smallExemptEmployer x then 0
  else x.cents

def wageExclusionRows (x : FicaPay) (homeWorker : Bool) (recognized social : Nat) : TradeRows :=
  let c := payCode3121 x
  let exempt (b : Bool) := ratioIf (b && !alwaysFica x.source) x.cents 100
  let reason (i : Nat) := clause (c.1.contains i) (!c.2) (TradeEffect.ratio x.cents 100)
  let farm := farmService x.site && x.inCash
  let paid := annualSiteCash x
  let repealed := traceIf true "Repealed"

  [[ratioIf true recognized 100],
   [ratioIf true social 100],
   [reason 2],
   [reason 3],
   [reason 4],
   [reason 5],
   [repealed],
   [exempt (laterSickPay x)],
   [reason 8],
   [reason 9],
   [reason 10],
   [reason 11],
   [reason 12],
   [reason 13],
   [reason 14],
   [reason 15],
   [reason 16],
   [reason 17],
   [reason 18],
   [reason 19],
   [reason 20],
   [reason 21],
   [exempt (!x.inCash && (x.site == .otherNonbusiness || x.site == .privateHome))],
   [exempt (x.site == .privateHome && x.inCash && paid < 280000)],
   [exempt (x.site == .otherNonbusiness && x.inCash && paid < 10000)],
   [exempt (farmService x.site && !x.inCash)],
   [exempt (farm && smallSiteExempt x)],
   [ratioIf (farm && paid ≥ 15000) recognized 100],
   [ratioIf (farm && farmGroupTest x) recognized 100],
   [traceIf (farm && x.customaryPieceRateHarvesterCommuting && x.priorFarmWeeks < 13) "Use individual test"],
   [repealed],
   [exempt (homeWorker && paid < 10000)],
   [reason 32],
   [reason 33],
   [reason 34],
   [reason 35],
   [reason 36],
   [reason 37],
   [reason 38],
   [reason 39],
   [reason 40],
   [exempt (smallExemptEmployer x)],
   [repealed],
   [reason 43],
   [reason 44],
   [reason 45],
   [reason 46],
   [reason 47],
   [reason 48],
   [reason 49],
   [reason 50],
   [traceIf true "Apply chapter 21 wage tests independently of chapter 24 regulations"]]


def householdPayTest (amount : Nat) : FicaPay := {cents := amount, site := .privateHome}
def harvestPayTest (weeks paid : Nat) : FicaPay :=
  {cents := paid, site := .cultivation, agricultureExpenditureCents := 250000,
   customaryPieceRateHarvesterCommuting := true, priorFarmWeeks := weeks}

theorem harvest_threshold_uses_preceding_year :
    remuneration3121 (harvestPayTest 12 14999) false = 0 ∧
    remuneration3121 (harvestPayTest 13 14999) false = 14999 ∧
    remuneration3121 (harvestPayTest 12 15000) false = 15000 := by decide +kernel

theorem domestic_threshold_2025 :
    remuneration3121 (householdPayTest 279999) false = 0 ∧
    remuneration3121 (householdPayTest 280000) false = 280000 := by decide +kernel

theorem deferral_recognized_once :
    remuneration3121 {cents := 300000, source := .nonqualifiedDeferral 2024 2025 false false} false = 300000 ∧
    remuneration3121 {cents := 300000, source := .nonqualifiedDeferral 2024 2025 false true} false = 0 := by decide +kernel

end TaxLaw.BusinessCreditsLaw
