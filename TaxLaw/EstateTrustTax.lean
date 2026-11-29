import TaxLaw.RealEstateTrusts

namespace TaxLaw.Funds
open Lean SourceReading

structure Proportion where
  sold : Nat
  assetsStart : Nat
  soldThreeYears : Nat
  assetsAtThreeStarts : Nat
  deriving Repr, ToJson, FromJson
def turnover (s : Proportion) :=
  s.assetsStart > 0 && (10*s.sold ≤ s.assetsStart ||
    (5*s.sold ≤ s.assetsStart && s.assetsAtThreeStarts > 0 &&
      10*s.soldThreeYears ≤ s.assetsAtThreeStarts))

structure Disposal where
  dealerRealtyNotForeclosure : Bool
  heldMonths : Nat
  rentalHoldingRequirementMetOrExcepted : Bool
  basisExpendituresTwoYears : Nat
  sellingPrice : Nat
  nonexceptedSales : Nat
  adjustedBasis : Proportion
  fmv : Proportion
  independentOrTaxableSubMarketingDevelopment : Bool
  gain : Nat
  deriving Repr, ToJson, FromJson

def protectedSale (s : Disposal) :=
  s.heldMonths ≥ 24 && s.rentalHoldingRequirementMetOrExcepted &&
    10*s.basisExpendituresTwoYears ≤ 3*s.sellingPrice &&
    (s.nonexceptedSales ≤ 7 ||
      (s.independentOrTaxableSubMarketingDevelopment && (turnover s.adjustedBasis || turnover s.fmv)))
def prohibited (s : Disposal) := s.dealerRealtyNotForeclosure && !protectedSale s
theorem independent_dealer_requirement (s : Disposal) (h : !s.dealerRealtyNotForeclosure) :
    !prohibited s := by simp_all [prohibited]
theorem after_seventh (s : Disposal) (h : 7 < s.nonexceptedSales) (protectedQ : protectedSale s) :
    s.independentOrTaxableSubMarketingDevelopment ∧
    (turnover s.adjustedBasis ∨ turnover s.fmv) := by
  simp [protectedSale] at protectedQ; grind

structure LeaseReturn where
  testsBeforeSale : Trust
  realPropertyInventorySale : Disposal
  incomeBeforeSaleForeclosureAndOtherTaxesUS : Nat
  incomeBeforeSaleForeclosureAndOtherTaxesCA : Nat
  eligibleForeclosureNet : Nat
  dividendsOrdinaryPaid : Nat
  spill : Option Spill
  foreclosureDividendPart : Nat
  excessNoncash : Nat
  redeterminedTaxBase : Nat
  records : Failure
  minimumApplies : Bool
  meetsEandPApprovedAllBasesNoOtherAdjustments : Bool
  deriving Repr, ToJson, FromJson

def testsAfter (x : LeaseReturn) : Trust :=
  let g := if prohibited x.realPropertyInventorySale then 0 else x.realPropertyInventorySale.gain
  let t := x.testsBeforeSale
  let m := t.income
  let next := {m with adjustedGross := m.adjustedGross+g,
                       broad95 := m.broad95+g,realEstate75 := m.realEstate75+g}
  {t with income := next}

def otherLevies (x : LeaseReturn) :=
  incomeCureCost (testsAfter x).income + x.redeterminedTaxBase +
    50000*x.testsBeforeSale.otherQualificationFailuresRelievedAndPenaltyPaid
def paidTrust (x : LeaseReturn) := x.dividendsOrdinaryPaid + (x.spill.map (previousYear true)).getD 0
def regularIncome (x : LeaseReturn) :=
  x.incomeBeforeSaleForeclosureAndOtherTaxesUS +
    (if prohibited x.realPropertyInventorySale then 0 else x.realPropertyInventorySale.gain)
def minimumPaid (x : LeaseReturn) :=
  let qualifying := (regularIncome x-otherLevies x) +
    (x.eligibleForeclosureNet-regular false x.eligibleForeclosureNet)
  (90*qualifying + 99)/100 - x.excessNoncash
def trustTaxable (ca : Bool) (x : LeaseReturn) :=
  if ca then x.incomeBeforeSaleForeclosureAndOtherTaxesCA + x.eligibleForeclosureNet +
    x.realPropertyInventorySale.gain - paidTrust x
  else regularIncome x - otherLevies x - (paidTrust x-x.foreclosureDividendPart)
structure PropertyTax where
  regularBase : Nat
  regularTax : Nat
  taxOnProhibited : Nat
  foreclosureTax : Nat
  cureAndRedetermination : Nat
  recordsPenalty : Nat
  total : Nat
  deriving Repr, ToJson, DecidableEq
def reitBill (ca : Bool) (x : LeaseReturn) : PropertyTax :=
  let base := trustTaxable ca x
  let reg := if ca then taxWithMinimum x.minimumApplies base else regular false base
  let sale := if !ca && prohibited x.realPropertyInventorySale then x.realPropertyInventorySale.gain else 0
  let seized := if ca then 0 else regular false x.eligibleForeclosureNet
  let levy := if ca then 0 else otherLevies x
  let penalty := recordsLevy x.records
  ⟨base,reg,sale,seized,levy,penalty,reg+sale+seized+levy+penalty⟩

def meetsTrust (x : LeaseReturn) :=
  qualified (testsAfter x) && minimumPaid x ≤ paidTrust x
def saleReturnValid (x : LeaseReturn) :=
  let g := x.realPropertyInventorySale
  x.meetsEandPApprovedAllBasesNoOtherAdjustments && g.dealerRealtyNotForeclosure &&
  g.sellingPrice > 0 && g.nonexceptedSales > 0 && g.gain ≤ g.sellingPrice &&
  [g.adjustedBasis,g.fmv].all (fun r => r.sold ≤ r.soldThreeYears && r.assetsStart ≤ r.assetsAtThreeStarts) &&
  plausible (testsAfter x) && x.foreclosureDividendPart ≤ min (paidTrust x) x.eligibleForeclosureNet &&
  x.spill.all validSpill
def trustRule (ca : Bool) := direct (fun x => saleReturnValid x && meetsTrust x) (reitBill ca)
def tax857 : Article "US:857" := ⟨trustRule false⟩
def reitTax : Article "CA:24872" := ⟨trustRule true⟩

structure PropertyResult where
  shelteredInventorySale : Bool
  met856Both : Bool
  minimumRequired : Nat
  paidOrdinary : Nat
  federal : Option PropertyTax
  california : Option PropertyTax
  combined : Option Nat
  deriving Repr, ToJson, DecidableEq
def filingResult (r : LeaseReturn) : PropertyResult :=
  let ok := meetsTrust r
  let f := reitBill false r
  let c := reitBill true r
  ⟨protectedSale r.realPropertyInventorySale,qualified (testsAfter r),minimumPaid r,paidTrust r,
    if ok then some f else none,if ok then some c else none,if ok then some (f.total+c.total) else none⟩
def trustRoll (x : LeaseReturn) : Except String PropertyResult :=
  if saleReturnValid x then .ok (filingResult x) else
    .error "Require ordinary inventory real estate, one net taxable gain, common sale basis, recomputed §857 fraction, E&P and one calendar year. Exclude special assets, capital-rate items, other cures, apportionment, excise and AMT."

theorem no_state_prohibited_tax (x : LeaseReturn) :
    (reitBill true x).taxOnProhibited = 0 ∧ (reitBill true x).foreclosureTax = 0 ∧
    (reitBill true x).recordsPenalty = (reitBill false x).recordsPenalty := by
  simp [reitBill]

def soldHouse (count := 7) (sub := 2000000) (independent := false) : LeaseReturn :=
  let a := assetsOwned sub
  let t : Trust := ⟨true,none,false,⟨false,335,false,false⟩,[a,a,a,a],
    ⟨1900000,1600000,2000000,false,450000,2000000⟩,0⟩
  let ratio : Proportion := ⟨1500000,10000000,3000000,30000000⟩
  let sale : Disposal := ⟨true,24,true,75000,250000,count,ratio,ratio,independent,50000⟩
  ⟨t,sale,450000,450000,0,450000,none,0,0,0,⟨false,false,false,false,false⟩,true,true⟩

theorem prohibited_transaction_tax :
    (reitBill false (soldHouse 7)).total = 10500 ∧
    (reitBill false (soldHouse 8)).total = 50000 ∧
    (reitBill true (soldHouse 7)).total = 4420 ∧
    (reitBill true (soldHouse 8)).total = 4420 ∧
    (reitBill false (soldHouse 8 2000000 true)).total = 10500 := by decide +kernel

end TaxLaw.Funds
