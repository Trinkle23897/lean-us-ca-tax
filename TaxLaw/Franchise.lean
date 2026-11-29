import TaxLaw.CompanyChecks
import TaxLaw.RetailChecks
import TaxLaw.SourceReading

namespace TaxLaw.Franchise
open California SourceReading Lean

-- Consolidate factors only after §25120 and §§25129–37
-- sourcing. Include agent/contractor sales and distributive
-- shares from partnerships and S corporations, exactly once.
def factor (own : Enterprise.Factor) (allocated : List Enterprise.Factor) :=
  (⟨own.here + (allocated.map (·.here)).sum,own.total + (allocated.map (·.total)).sum⟩ : Enterprise.Factor)

structure Additional where
  sales : List Enterprise.Factor
  property : List Enterprise.Factor
  payroll : List Enterprise.Factor

def nexus (a : Corp.Activities) (f : Additional) :=
  if (a.sales :: a.property :: a.payroll :: f.sales ++ f.property ++ f.payroll).any
    (fun t => t.here > t.total) then none else
  Corp.nexus {a with sales := factor a.sales f.sales, property := factor a.property f.property,
                      payroll := factor a.payroll f.payroll}

def presence : Article "CA:23101" := ⟨direct (fun _ : Corp.Activities × Additional => true)
  (fun t => nexus t.1 t.2)⟩

structure Purchasing where
  onlyOutsideUsePurchasesOrSchool : Bool
  procurementDutiesLimited : Bool
  unitaryOtherStaff : Nat
  unitaryOutsidePlantStaff : Nat
  petitioned : Bool
  grantedNoBusiness : Bool
  grantedNoSource : Bool
  effectiveYearsElapsed : Nat
  qualifiedBy1978_01_01 : Bool
  corporateInStateEmployees : Nat

def permissible (p : Purchasing) :=
  p.onlyOutsideUsePurchasesOrSchool && p.procurementDutiesLimited &&
    p.unitaryOtherStaff ≤ 100 && p.unitaryOtherStaff+p.unitaryOutsidePlantStaff ≤ 200

def live (p : Purchasing) :=
  permissible p && (p.qualifiedBy1978_01_01 || p.effectiveYearsElapsed < 5) &&
    (p.grantedNoBusiness || p.grantedNoSource)

def agency (p : Purchasing) :=
  (permissible p,p.petitioned,live p && p.grantedNoBusiness,live p && p.grantedNoSource,
   if live p then some (2,15) else none, live p && p.corporateInStateEmployees > 100)

-- Second component waives confidentiality only for petition
-- facts and evidence. The final two components give reporting
-- interval after fiscal close in months and days, and annual
-- reporting by sellers of their attributable in-state workers.
def office : Article "CA:23101.5" := ⟨direct (fun _ => true) agency⟩

theorem petition_not_grant (p : Purchasing) (b : p.grantedNoBusiness = false)
    (s : p.grantedNoSource = false) : live p = false := by simp [live,b,s]

structure Passive where
  holdsOrFormedToHoldCorporateStockOrBonds : Bool
  trades : Bool
  onlyReceivesAndDisbursesDividendsOrInterest : Bool

def passive : Article "CA:23102" := ⟨direct (fun x : Passive =>
  x.holdsOrFormedToHoldCorporateStockOrBonds && !x.trades && x.onlyReceivesAndDisbursesDividendsOrInterest)
  (fun _ => "No Chapter 2 doing business under this provision. Minimum and source income need separate tests.")⟩

structure Exhibition where
  soleActivity513d3A : Bool
  taxableYearDaysOrParts : Nat
  reportableGroupGrossCents : Nat
  deriving Repr, ToJson, FromJson

def showEligible (domestic : Bool) (x : Exhibition) :=
  !domestic && x.soleActivity513d3A && x.taxableYearDaysOrParts ≤ 7 &&
    x.reportableGroupGrossCents ≤ 1000000

def convention : Article "CA:23104" := ⟨direct
  (fun x : Bool × Exhibition => showEligible x.1 x.2) (fun _ => "Not doing business under Part 11")⟩

theorem subject_to_group (x : Exhibition) (domestic : Bool)
    (high : x.reportableGroupGrossCents > 1000000) : showEligible domestic x = false := by
  simp [showEligible,Nat.not_le.mpr high]

def duration : Article "CA:23113" := ⟨direct (fun months : Nat => months ≤ 12)
    (fun _ => "Short period alone does not eliminate tax.")⟩
def formation : Article "CA:23114" := ⟨direct Corp.shortYear (fun _ =>
    "No Chapter 2 taxes. Do not use up the first or second taxable year for §23153(e),(f)(1).")⟩

-- Compare two legal questions for one out-of-state convention
-- retailer. The specified sales order is already represented in
-- the year's earnings. Never add use tax collected to own tax.
structure Exhibitor where
  company : Corp.Corporation2025
  corporateTest : Exhibition
  transaction : Retail.Transaction2025
  deriving ToJson, FromJson, Repr

structure Report where
  showException23104 : Bool
  representative6203 : Bool
  company : Corp.Both
  retail : Retail.Duty
  deriving ToJson, Repr

def exhibit (x : Exhibitor) : Except String Report := do
  let s := x.transaction
  let c := x.company
  let a := c.state.activities
  let test := x.corporateTest
  let .onlyTradeShows rolling _ _ := s.seller.representative
    | throw "Specify trade-show days, prior net income and whether this order arose there"
  if !test.soleActivity513d3A || test.taxableYearDaysOrParts = 0 ||
    rolling < test.taxableYearDaysOrParts || test.taxableYearDaysOrParts > a.daysInYear ||
    s.platform.isSome || s.seller.officeOrPlace || c.state.bankOrFinancial ||
    a.commerciallyDomiciledHere || !a.activeForProfit || c.state.solicitation.isSome then
    throw "Review outside exhibitor, sole convention activity, financial status or solicitation protection"
  let sale ← Retail.calculate s
  let original ← Corp.calculate c
  let excluded := showEligible a.incorporatedHere test
  let result := if excluded then Corp.combine c (original.caBeforeLoss-c.nonbusinessHere) false else original
  if c.us.regularFTC > result.federal.regular then throw "Review regular foreign credit"
  return ⟨excluded,Retail.representative s.seller.representative,result,sale⟩

def fair (days : Nat) (onSiteOrder : Bool) : Exhibitor :=
  let a := {Cases.regularCA with
    incorporatedHere := false, qualifiedHere := false, commerciallyDomiciledHere := false,
    sales := ⟨10000,100000⟩, payroll := ⟨0,40000⟩, property := ⟨0,9000⟩}
  let company := {Cases.company with
     operatingProfit := 20000, state := {activities := a, apportionment := .singleSales}}
  let sale := Cases.jewelry 0
  let seller := {sale.seller with
     representative := .onlyTradeShows days 0 onSiteOrder,
     engagedInAllApplicableDistricts := onSiteOrder}
  ⟨company,⟨true,days,1000000⟩,{sale with seller}⟩

theorem days_differ (x : Exhibition) (d : x.taxableYearDaysOrParts = 8) :
    showEligible false x = false ∧ Retail.representative (.onlyTradeShows 8 0 false) = false ∧
    Retail.representative (.onlyTradeShows 8 0 true) = true := by simp [showEligible,d,Retail.representative]

end TaxLaw.Franchise
