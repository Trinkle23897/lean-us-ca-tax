import TaxLaw.MarketEntries
import TaxLaw.StatementPair

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (Resolution resolve permits prescribed_effect)

deriving instance Repr, ToJson, FromJson for Preparers.Funds
structure ZoneReportingFacts where
  fund : Preparers.Funds
  qualifiedFund : Bool
  qualifiedBusiness : Bool
  rural : Bool
  directProperty : Bool
  stockHeld : Bool
  partnershipHeld : Bool
  disposingInvestors : Nat
  -- Monthly full-time count, reportable aggregate non-full-time hours.
  employment : List (Nat × Nat)
  deriving Repr, ToJson, FromJson
structure ZoneReportCharge where
  annualReturn : Bool
  dispositionStatements : Nat
  businessStatement : Bool
  employeeMonthNumerator : Nat
  employeeMonthDenominator : Nat
  threshold : Nat
  perDay : Nat
  cap : Nat
  totalDollars : Nat
  deriving Repr, DecidableEq, ToJson
def opportunityReport (x : ZoneReportingFacts) : ZoneReportCharge :=
  let q := x.fund
  let active := q.start.stamp > 20250704 && x.qualifiedFund
  let business := active && x.qualifiedBusiness && (x.directProperty || x.stockHeld || x.partnershipHeld)
  let factor := if q.deliberateFailure then 5 else 1
  let big := Preparers.ix q 10000000 10000
  let cap := Preparers.ix q (factor*(if q.assetsEnd > big then 50000 else 10000)) 1000
  ⟨active,if active then x.disposingInvestors else 0,business,
   (x.employment.map (fun p => 120*p.1+p.2)).sum,120*x.employment.length,big,
   Preparers.ix q (factor*500) 10,cap,if active then Preparers.fundFine q else 0⟩
def chargeZoneReport (x : ZoneReportingFacts) : Option ZoneReportCharge := do
  guard (x.fund.start.valid && x.fund.indexDenom > 0 && x.fund.requiredYear ≥ x.fund.start.year)
  return opportunityReport x
-- Effective adjustment reproducing all five indexed amounts in Rev. Proc. 2025-32 §4.59.
def fundFirstYear : ZoneReportingFacts :=
  ⟨⟨⟨2026,1,1⟩,2027,201,true,10230001,23,1000⟩,true,true,false,false,true,false,3,[(2,180)]⟩
theorem new_fund_reporting_cutoff :
    (opportunityReport {fundFirstYear with fund := {fundFirstYear.fund with start := ⟨2025,7,4⟩}}).annualReturn = false ∧
    (opportunityReport fundFirstYear).totalDollars = 255000 ∧
    (opportunityReport {fundFirstYear with fund := {fundFirstYear.fund with assetsEnd := 10230000}}).totalDollars = 51000 :=
  by decide +kernel

def zonePenaltyRows (x : ZoneReportingFacts) : TradeRows :=
  let v := opportunityReport x
  let f := x.fund
  let annual := v.annualReturn
  let big := f.assetsEnd > v.threshold
  let ok (b : Bool) := traceIf b "Applicable duty"

  List.flatten
    [[[valueIf annual v.totalDollars],
      [valueIf (annual && !big) v.cap],
      [valueIf (annual && big) v.cap],
      [ok (annual && f.deliberateFailure)],
      [valueIf (annual && f.deliberateFailure) v.perDay],
      [valueIf (annual && f.deliberateFailure && !big) v.cap],
      [valueIf (annual && f.deliberateFailure && big) v.cap]],
     List.replicate 3 [ok (annual && f.requiredYear > 2025)],
     [[valueIf annual v.perDay],
      [valueIf annual v.threshold],
      [valueIf annual v.cap]]]

def zoneFundReturnRows (x : ZoneReportingFacts) : TradeRows :=
  let v := opportunityReport x
  let annual := v.annualReturn
  let inv := annual && (x.stockHeld || x.partnershipHeld)
  let directProperty := annual && x.directProperty
  let exits := annual && x.disposingInvestors > 0

  [[traceIf annual "Annual return"],
   [traceIf annual "Annual return"],
   [traceIf annual "Fund name address and TIN"],
   [traceIf annual "Corporation or partnership"],
   [traceIf annual "Assets per statutory testing date"],
   [traceIf annual "Qualified property per testing date"],
   [traceIf inv "Each portfolio investment"],
   [traceIf inv "Portfolio identity"],
   [traceIf inv "Industry codes"],
   [traceIf inv "Tracts"],
   [traceIf inv "Investment as tested"],
   [traceIf inv "Owned tangible property as tested"],
   [traceIf inv "Leased tangible property as tested"],
   [traceIf inv "Residential units"],
   [traceIf inv "Monthly average FTE"],
   [traceIf directProperty "Direct business property"],
   [traceIf directProperty "Industry codes"],
   [traceIf directProperty "Tract"],
   [traceIf directProperty "Tenure"],
   [traceIf directProperty "Aggregate value"],
   [traceIf directProperty "Residential units"],
   [traceIf directProperty "Monthly average FTE"],
   [traceIf exits "Each disposing investor"],
   [traceIf exits "Investor identity"],
   [traceIf exits "Acquisition dates"],
   [traceIf exits "Disposition dates and amounts"],
   [traceIf annual "Additional prescribed information"],
   [countIf annual x.disposingInvestors],
   [traceIf exits "Contact name address and phone"],
   [traceIf exits "Disposing investor information"],
   [checkIf annual "Subchapter Z"],
   [checkIf annual "Subchapter Z"],
   [countIf annual v.employeeMonthNumerator, countIf annual v.employeeMonthDenominator],
   [countIf annual (x.employment.map (·.1)).sum],
   [countIf annual (x.employment.map (·.2)).sum],
   [traceIf (annual && x.rural) "Rural fund"],
   [traceIf (annual && x.rural) "Rural fund"],
   [checkIf (annual && x.rural) "§1400Z-2(b)(2)(C)"],
   [checkIf (annual && x.rural) "§1400Z-2(b)(2)(C)"]]

def zoneBusinessStatementRows (x : ZoneReportingFacts) : TradeRows :=
  let v := opportunityReport x
  let ok (b : Bool) := traceIf b "Applicable duty"

  List.flatten
    [[[traceIf v.businessStatement "Furnish written statement to fund"],
      [traceIf v.businessStatement "Furnish written statement to fund"],
      [ok (v.businessStatement && x.directProperty)],
      [ok (v.businessStatement && x.stockHeld)],
      [ok (v.businessStatement && x.partnershipHeld)],
      [checkIf v.businessStatement "Subchapter Z"]],
     List.replicate 3 [checkIf (v.businessStatement && x.rural) "Rural substitution under §1400Z-2(b)(2)(C)"]]

def zoneReportsCalcRule (k : String) (x : ZoneReportingFacts) : Option (Resolution ZoneReportCharge) := do
  guard (["US:6726","US:6039K","US:6039L"].contains k)
  let r ← chargeZoneReport x
  return .onlyWhen true r r

theorem zoneReportsCalc_exact (k : String) (x : ZoneReportingFacts) (r : ZoneReportCharge) :
    resolve (zoneReportsCalcRule k) x = some r ↔ permits (zoneReportsCalcRule k) x r :=
  prescribed_effect _ _ _

inductive ZoneReportsQuestion where
  | zonePenalty (facts : ZoneReportingFacts)
  | zoneFundReturn (facts : ZoneReportingFacts)
  | zoneBusinessStatement (facts : ZoneReportingFacts)
  deriving Repr, ToJson, FromJson

def zoneReportsPlan : ZoneReportsQuestion → Plan TradeEffect
  | .zonePenalty x => ⟨"US:6726",zonePenaltyRows x⟩
  | .zoneFundReturn x => ⟨"US:6039K",zoneFundReturnRows x⟩
  | .zoneBusinessStatement x => ⟨"US:6039L",zoneBusinessStatementRows x⟩

abbrev zoneReportsRule := readPlan zoneReportsPlan
theorem zoneReports_cases (k : String) (x : ZoneReportsQuestion) (v : Judgments TradeEffect) :
    resolve (zoneReportsRule k) x = some v ↔ permits (zoneReportsRule k) x v :=
  prescribed_effect _ _ _

end TaxLaw.BusinessCreditsLaw
