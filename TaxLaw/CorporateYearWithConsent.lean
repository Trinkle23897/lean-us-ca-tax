import TaxLaw.UndistributedCompanyIncome
import TaxLaw.HeldTax

namespace TaxLaw.CorporateEarningsLaw
open Lean
open ReturnsAndCollectionLaw (Resolution resolve permits prescribed_effect)

/-- Calendar-year standalone ordinary domestic C company. Only ordinary
    rents, simple passive receipts and personal services in the §543 test.
    No special deductions, foreign tax, charity, property limitation, §951,
    controlled group, or capital adjustments. State accruals already satisfy
    the timing assumptions in Corp.Corporation2025. -/
structure AnnualCompany where
  company : Corp.Corporation2025
  scopeAllocationsAndAccrualsEstablished : Bool
  book : HeldCompany.RentBook
  maxFiveAttributedInLastHalf : Nat
  totalValueAtPeak : Nat
  excessAccumulation : Bool
  preponderanceToContrary : Bool
  independentPurposeFinding : Option Bool
  credit : CreditFacts
  allowablePrecedingLoss545 : Nat
  dividends : DividendPeriod
  deriving Repr, FromJson, ToJson

def completeRecord (y : AnnualCompany) :=
  y.scopeAllocationsAndAccrualsEstablished && !y.company.us.retained.isSome &&
    y.company.us.regularFTC == 0 && !y.company.state.bankOrFinancial &&
    dated y.dividends && y.dividends.starts.stamp == 20250101 && y.dividends.closes.stamp == 20251231 &&
    HeldCompany.validBook y.book && HeldCompany.adjustedGross y.book > 0 &&
    y.totalValueAtPeak > 0 && y.maxFiveAttributedInLastHalf ≤ y.totalValueAtPeak &&
    y.credit.groupAllocation1561.isNone

-- Carryovers and deficiency dividends stay out of the §543(a)(2) test.
-- Use exact fifths, so the 20% limit cannot move the eligibility threshold
-- through intermediate rounding.
def rentalDividendFifths (d : DividendPeriod) (net : Int) :=
  5*(paidNow d + allConsents d) + phcFollowingFifths d net
def rentException (b : HeldCompany.RentBook) (divFifths : Nat) :=
  2*HeldCompany.adjustedRents b ≥ HeldCompany.adjustedGross b &&
    2*divFifths + b.ordinaryGross ≥ 10*HeldCompany.beforeRents b
theorem agrees_on_integral_dividends (b : HeldCompany.RentBook) (div : Nat) :
    rentException b (5*div) = HeldCompany.excludeRent b div := by
  have h : 2*(5*div) = 10*div := by omega
  simp [rentException,HeldCompany.excludeRent,h]

structure AnnualTax where
  adjustedOrdinaryGross : Nat
  countedAsHolding : Nat
  rentExcluded : Bool
  consent : Nat
  possiblePostYearPHCFifths : Nat
  charge : Retained.Charge
  earningsCredit : Nat
  appliedDividendsFifths : Nat
  surtaxCents : Nat
  federalTax : Nat
  stateTax : Int
  total : Int
  deriving Repr, DecidableEq, ToJson

def calculateCompany (y : AnnualCompany) : Option AnnualTax := do
  guard (completeRecord y)
  let ordinary ← (Corp.calculate y.company).toOption
  let f := ordinary.federal
  guard (f.beat == 0 && f.addedCAMT == 0)
  let b := y.book
  let d := y.dividends
  let net : Int := f.beforeLoss - f.netTax - y.allowablePrecedingLoss545
  let test := rentalDividendFifths d net
  let exclude := rentException b test
  -- If deciding status would depend on an unmade or smaller election,
  -- resolve §543(a)(2)(B)(ii)'s limited incorporation of §563(b) separately.
  let capacity := rentalDividendFifths {d with electedOnReturn := paidLater d} net
  guard (exclude == rentException b capacity)
  let gross := HeldCompany.adjustedGross b
  let passive := HeldCompany.beforeRents b + if exclude then 0 else HeldCompany.adjustedRents b
  let phc := 5*passive ≥ 3*gross && 2*y.maxFiveAttributedInLastHalf > y.totalValueAtPeak
  let s : SurtaxStatus := ⟨phc,false,false,y.excessAccumulation,y.preponderanceToContrary,
      y.credit.mereHolding,y.independentPurposeFinding,0⟩
  guard (phc || !(determinative s && s.avoidShareholderTaxByAccumulation == some false))
  let accumulates ← subject532 s
  let tax := Retained.classify phc false false accumulates
  let allowance := if accumulates then earningsCredit y.credit (aetPaid d) 0 else 0
  let paid := if phc then phcPaidFifths d net else if accumulates then 5*aetPaid d else 0
  let subtotal := if phc then net else f.beforeLoss - f.netTax - allowance
  let baseFifths := (5*subtotal - paid).toNat
  let cents := if tax = .none then 0 else 4*baseFifths
  let federal := f.netTax + Retained.rounded cents
  return ⟨gross,passive,exclude,allConsents d,phcFollowingFifths d net,
    tax,allowance,paid,cents,federal,ordinary.california.tax,ordinary.california.tax + federal⟩

theorem exact_tax_unit (base : Nat) : 4*(5*base) = Retained.cents .holding base ∧
    4*(5*base) = Retained.cents .accumulated base := by
  rw [(Retained.rates base).1,(Retained.rates base).2.1]
  omega

def twoTaxRule (key : String) (y : AnnualCompany) : Option (Resolution AnnualTax) :=
  if ["US:531","US:535","US:541","US:543","US:545","US:561","US:563","US:565"].contains key then
    (calculateCompany y).map fun r => .onlyWhen true r r
  else none
theorem twoTax_cases (k : String) (q : AnnualCompany) (v : AnnualTax) :
    resolve (twoTaxRule k) q = some v ↔ permits (twoTaxRule k) q v :=
  prescribed_effect _ _ _

def rentCompany (day : Nat) (purpose : Bool) : AnnualCompany :=
  let credit := {accumulation.credit with postYearDividendAssignedToPriorBy563a := 0}
  ⟨Cases.company,true,(HeldCompany.estate 20000).rents,5800,10000,false,false,some purpose,
    credit,0,electedAfterClose day⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem simultaneous_consent_and_election :
    calculateCompany (rentCompany 15 false) =
      some ⟨280000,62000,true,6000,20000,.none,0,0,0,19144,8840,27984⟩ ∧
    calculateCompany (rentCompany 15 true) =
      some ⟨280000,62000,true,6000,20000,.accumulated,14000,155000,540320,24547,8840,33387⟩ ∧
    calculateCompany (rentCompany 16 true) =
      some ⟨280000,202000,false,6000,0,.holding,0,130000,920320,28347,8840,37187⟩ ∧
    calculateCompany (rentCompany 16 false) = calculateCompany (rentCompany 16 true) :=
  by decide +kernel

end TaxLaw.CorporateEarningsLaw
