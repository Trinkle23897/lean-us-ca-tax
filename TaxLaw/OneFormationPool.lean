import TaxLaw.CompanyBusinessTests
import TaxLaw.CompanyOrganizingCosts
import TaxLaw.RedemptionOfDebt
import TaxLaw.InterestReturn

namespace TaxLaw.CorporateEarningsLaw
open Lean
open CodeConstructionLaw (Plan Judgments readPlan)
open ReturnsAndCollectionLaw (resolve permits prescribed_effect Resolution)
open CompanyGroupLaw (OrganizingYear ExpenseYear IssuerRedemption)
open California (Date)

structure FormationBill where
  paidOrIncurred : Date
  incidentToCreation : Bool
  onCapitalAccount : Bool
  amortizableOnLimitedLife : Bool
  issuingSharesOrTransferringAssets : Bool
  dollars : Nat
  deriving Repr, ToJson, FromJson
def organizationBill (i : FormationBill) :=
  Improvement.creation ⟨i.incidentToCreation,i.onCapitalAccount,i.amortizableOnLimitedLife,
    i.issuingSharesOrTransferringAssets,i.dollars,false,0,0⟩

-- All the organizational outlays of one corporation, through the
-- beginning-business return. §195 and syndication have separate treatment.
structure OrganizingCalendar where
  bills : List FormationBill
  started : Date
  completeCalendarYearPool : Bool
  timelyOptedToCapitalizeUS : Bool
  earlierFederalElectionEstablished : Bool
  stateTimelyElectionMonths : Option Nat
  periodAlwaysHonored : Bool
  deriving Repr, FromJson, ToJson
def poolIn2025 (state : Bool) (x : OrganizingCalendar) : OrganizingYear :=
  let items := x.bills.filter organizationBill
  let total := (items.map (·.dollars)).sum
  let earliest := items.foldl (fun d i =>
    if i.paidOrIncurred.stamp < d.stamp then i.paidOrIncurred else d)
    (⟨x.started.year,12,31⟩ : Date)
  let election := if state then x.stateTimelyElectionMonths.isSome else
    !x.timelyOptedToCapitalizeUS &&
      (20110816 < earliest.stamp || x.earlierFederalElectionEstablished)
  let months := if state then x.stateTimelyElectionMonths.getD 180 else 180
  let start := 12*x.started.year+x.started.month
  ⟨true,⟨true,true,true,false,total,election,months,12*2026+1-start⟩,
   earliest,⟨x.started.year,1,1⟩,12*2025+1-start,election,x.periodAlwaysHonored⟩

def calendarRecovery (s : Bool) (x : OrganizingCalendar) : Option ExpenseYear := do
  guard (x.completeCalendarYearPool && x.started.valid && x.started.year ≤ 2025 &&
    x.bills.all (fun b => b.paidOrIncurred.valid && b.paidOrIncurred.year ≤ x.started.year))
  let y := poolIn2025 s x
  guard (x.periodAlwaysHonored && y.expenditure.chosenAndRetainedMonths ≥ 180 &&
    (s || 20110816 < y.paidOrIncurred.stamp || x.timelyOptedToCapitalizeUS ||
      x.earlierFederalElectionEstablished))
  let allowed ← CompanyGroupLaw.createdEntity s y
  return allowed.getD ⟨0,0,1,y.expenditure.cost⟩
def billDetails (items : List FormationBill) : List Finding :=
  [amountIf true ((items.filter organizationBill).map (·.dollars)).sum,
   instructionIf (items.any (fun i => i.incidentToCreation && !i.issuingSharesOrTransferringAssets))
     "Costs directly incident to organization, excluding share issuance and asset transfer.",
   instructionIf (items.any (·.onCapitalAccount)) "Chargeable to capital.",
   instructionIf (items.any (·.amortizableOnLimitedLife)) "Amortizable over a hypothetical limited life."]
def formationFindings (s : Bool) (x : OrganizingCalendar) :=
  let y := poolIn2025 s x
  let a := calendarRecovery s x
  let e := a.getD ⟨0,0,1,0⟩
  let elected := a.isSome && CompanyGroupLaw.electsCost s y
  let timing := instructionIf elected
    "Adhere to original election and period. Return deadline includes extensions." ++
    instructionIf (elected && !s && 20110816 < y.paidOrIncurred.stamp)
      "Reg. §1.248-1(c) deems election in the year business starts unless timely capitalized." ++
    instructionIf (a.isSome && !elected) "Keep these costs capitalized." ++
    reviewIf a.isNone "Verify expense dates, complete pool, calendar periods and election history."
  let begin := elected && x.started.year == 2025
  let current := amountIf begin e.immediate
  let aggregate := amountIf elected y.expenditure.cost
  let ceiling := amountIf elected (5000-(y.expenditure.cost-50000))
  let ratable := shareIf elected
    (e.yearlyNumerator-e.immediate*e.monthsDenominator) e.monthsDenominator
  (timing,current,aggregate,ceiling,ratable)

def conversionFindings (s : Bool) (x : IssuerRedemption) : List Finding :=
  let bar := CompanyGroupLaw.premiumBar s x
  [optionalAmount bar ++
     instructionIf (bar.isSome && !CompanyGroupLaw.priorBinding x && x.paidOrIncurredByIssuerOfDebt &&
       x.convertibleIssuerOr1563a1Group) "Disallow excess over adjusted issue price and normal call premium, less the borrowing-only excess proved to this jurisdiction." ++
     instructionIf (bar.isSome && CompanyGroupLaw.priorBinding x)
       "Binding specified call premium by April 22, 1969. Apply other deductibility requirements." ++
     reviewIf bar.isNone "Check the original contract, issue adjustments and effective dates.",
   amountIf bar.isSome (CompanyGroupLaw.issueAfterInterest s x)]

inductive CorporateCharges where
  | organizationUS (x : OrganizingCalendar)
  | conversionUS (x : IssuerRedemption)
  | organizationCA (x : OrganizingCalendar)
  | definitionCA (x : List FormationBill)
  | electionCA (x : OrganizingCalendar)
  | conversionCA (x : IssuerRedemption)
  deriving Repr, FromJson, ToJson
def chargesPlan : CorporateCharges → Plan Effect
  | .organizationUS x =>
    let (timing,current,cost,cap,monthly) := formationFindings false x
    ⟨"US:248",[timing,current,cost,cap,monthly] ++ billDetails x.bills ++ [timing]⟩
  | .conversionUS x => ⟨"US:249",conversionFindings false x⟩
  | .organizationCA x =>
    let (timing,current,cost,cap,monthly) := formationFindings true x
    ⟨"24407",[timing ++ monthly,current,cost,cap,current,
      dateIf (20050101 ≤ (poolIn2025 true x).paidOrIncurred.stamp) ⟨2005,1,1⟩]⟩
  | .definitionCA x => ⟨"24408",billDetails x⟩
  | .electionCA x =>
    let y := poolIn2025 true x
    ⟨"24409",[(formationFindings true x).1 ++
      instructionIf (CompanyGroupLaw.electsCost true y)
        "Election year begins after 1960. Eligible outlays start June 23, 1961."]⟩
  | .conversionCA x =>
    ⟨"24439",conversionFindings true x ++
      [instructionIf (CompanyGroupLaw.priorBinding x) "Preexisting binding obligation.",
       dateIf (20150101 ≤ x.repurchased.stamp) ⟨2015,1,1⟩]⟩
abbrev companyChargesRule := readPlan chargesPlan
theorem companyCharges_cases (k : String) (q : CorporateCharges) (r : Judgments Effect) :
    resolve (companyChargesRule k) q = some r ↔ permits (companyChargesRule k) q r :=
  prescribed_effect _ _ _

def incorporationBills (last : Nat) : OrganizingCalendar :=
  let b : FormationBill := ⟨⟨2025,1,1⟩,true,true,true,false,50000⟩
  ⟨[b,{b with dollars := last},{b with issuingSharesOrTransferringAssets := true}],
    ⟨2025,7,1⟩,true,false,false,some 216,true⟩
theorem multiple_bills_share_one_ceiling :
    (calendarRecovery false (incorporationBills 4999)).map (·.immediate) = some 1 ∧
    (calendarRecovery false (incorporationBills 5000)).map (·.immediate) = some 0 ∧
    calendarRecovery true {incorporationBills 4500 with stateTimelyElectionMonths := some 179} = none :=
  by decide +kernel
theorem formation_cost_preserved (s : Bool) (x : OrganizingCalendar) :
    let p := CompanyGroupLaw.organizationPool (poolIn2025 s x)
    (CompanyGroupLaw.poolForPeriod p).yearlyNumerator +
      CompanyGroupLaw.elapsedRecovery p p.monthsBefore +
      (CompanyGroupLaw.poolForPeriod p).remainingNumerator = p.cost*p.monthsElected := by
  apply CompanyGroupLaw.all_periods_conserve_cost
  change 12*2025+1-(12*x.started.year+x.started.month) ≤ 12*2026+1-(12*x.started.year+x.started.month)
  omega

inductive CompanyExpense where
  | organization (pool : OrganizingCalendar)
  | premium (us ca : IssuerRedemption)
  deriving Repr, FromJson, ToJson
structure ChargeYear where
  firmBeforeCharges : Corp.Corporation2025
  expense : CompanyExpense
  sameBusinessExpenseOtherwiseDeductibleAndAdjustmentsVerified : Bool
  deriving Repr, FromJson, ToJson
structure ChargeReturns where
  federalAllowed : Nat
  stateAllowed : Nat
  taxes : CompanyTaxes
  deriving Repr, ToJson, DecidableEq

def amountAfterBars (s : Bool) : CompanyExpense → Option Nat
  | .organization x => (calendarRecovery s x).map fun e =>
      (e.yearlyNumerator+e.monthsDenominator/2)/e.monthsDenominator
  | .premium u v => do
    guard (u.issued.stamp == v.issued.stamp && u.repurchased.stamp == v.repurchased.stamp &&
      u.repurchasePrice == v.repurchasePrice && u.repurchased.year == 2025 &&
      u.paidOrIncurredByIssuerOfDebt && v.paidOrIncurredByIssuerOfDebt)
    let d := if s then v else u
    let bar ← CompanyGroupLaw.premiumBar s d
    let adjusted := CompanyGroupLaw.issueAfterInterest s d
    guard (d.repurchasePrice ≥ adjusted)
    return d.repurchasePrice-adjusted-bar
def companyWithCharges (x : ChargeYear) : Option ChargeReturns := do
  guard (x.sameBusinessExpenseOtherwiseDeductibleAndAdjustmentsVerified &&
    Payout.commonC x.firmBeforeCharges)
  let us ← amountAfterBars false x.expense
  let ca ← amountAfterBars true x.expense
  let c ← (Corp.calculate (Interest.deductCompany x.firmBeforeCharges us ca)).toOption
  return ⟨us,ca,companyTaxLines c⟩
def chargeReturnsRule (k : String) (x : ChargeYear) : Option (Resolution ChargeReturns) :=
  let applicable := match x.expense with
    | .organization _ => ["US:248","24407","24408","24409"]
    | .premium .. => ["US:249","24439"]
  if applicable.contains k then (companyWithCharges x).map fun r => .onlyWhen true r r else none
theorem chargeReturns_cases (k : String) (x : ChargeYear) (r : ChargeReturns) :
    resolve (chargeReturnsRule k) x = some r ↔ permits (chargeReturnsRule k) x r :=
  prescribed_effect _ _ _
def openInJuly : ChargeYear :=
  ⟨{Cases.newCorp with operatingProfit := 100000},.organization (incorporationBills 4500),true⟩
def paidOnConvertible : ChargeYear :=
  let u := CompanyGroupLaw.partialBorrowingCost
  ⟨Cases.company,.premium u {u with establishedBorrowingOnly := 0},true⟩
def expensesToReturns (c : ChargeYear) :=
  (companyWithCharges c).map fun r =>
    (r.federalAllowed,r.stateAllowed,r.taxes.federalBeforeLoss,r.taxes.californiaBeforeLoss)
theorem charges_reach_independent_bases :
    expensesToReturns openInJuly = some (2300,2000,89037,98000) ∧
    expensesToReturns paidOnConvertible = some (4200,1200,87066,98800) :=
  by decide +kernel
end TaxLaw.CorporateEarningsLaw
