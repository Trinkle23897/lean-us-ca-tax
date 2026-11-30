import TaxLaw.TestedIncomeByPeriod
import TaxLaw.ForeignDividendPortions

namespace TaxLaw.CorporateEarningsLaw
open Lean (FromJson ToJson)
open California (Date)
inductive DomesticInvestmentKind where
  | tangible | stock | obligation | pledgeOrGuarantee
  | patentCopyright | invention | secretProcess | similarRight | otherwiseOutside
  deriving Repr, DecidableEq, ToJson, FromJson
inductive InvestmentException where
  | governmentCash | bankDeposit | holdingDeposit (controlBP : Nat)
  | acquiredForExport | tradeCredit (peak ordinary : Nat)
  | overseasTransport | insuranceReserves (amount : Nat)
  | outsideDomesticIssuer (shareholder : Bool) (ownedByShareholdersBP : Nat)
  | movableResourceEquipment | qualifyingDealerMargin (amount : Nat) | liquidDealerCollateral (amount : Nat)
  | dealerSecurity (forCustomers timelyDisposed : Bool)
  | noncorporateDebt (usShareholder partnershipEstateTrustRelated : Bool)
  | none
  deriving Repr, ToJson, FromJson
structure DomesticInvestment where
  kind : DomesticInvestmentKind
  dateAcquired : Date
  basisForEarnings : Nat
  liability : Nat
  exception : InvestmentException := .none
  rightsAcquiredOrDevelopedForUS : Bool := false
  tradeOrServiceReceivableFromRelatedUS : Bool := false
  obligatedUSPerson : Bool := false
  assignedTaxedECI : Nat := 0
  deriving Repr, ToJson, FromJson
def coveredRight (a : DomesticInvestment) :=
  a.kind matches .patentCopyright | .invention | .secretProcess | .similarRight
def statutoryProperty (a : DomesticInvestment) :=
  a.dateAcquired.stamp > 19621231 && a.kind != .otherwiseOutside && (!coveredRight a || a.rightsAcquiredOrDevelopedForUS)
def overridesExceptions (a : DomesticInvestment) :=
  a.tradeOrServiceReceivableFromRelatedUS && a.obligatedUSPerson
def detachedValue (a : DomesticInvestment) :=
  let total := a.basisForEarnings-a.liability
  match a.exception with
  | .none => 0
  | .holdingDeposit p => if p > 8000 && p ≤ 10000 then total else 0
  | .tradeCredit highest ordinary => if highest ≤ ordinary then total else 0
  | .insuranceReserves n | .qualifyingDealerMargin n | .liquidDealerCollateral n => min n total
  | .outsideDomesticIssuer shareholder p => if !shareholder && p < 2500 then total else 0
  | .dealerSecurity inventory timely => if inventory && timely then total else 0
  | .noncorporateDebt owned related => if !owned && !related then total else 0
  | _ => total
def domesticValue (a : DomesticInvestment) :=
  Overseas.propertyNet (statutoryProperty a) (overridesExceptions a) a.basisForEarnings
    a.liability (detachedValue a) a.assignedTaxedECI

structure AssetClosing where
  quarter : Date
  assets : List DomesticInvestment
  deriving Repr, ToJson, FromJson
structure InvestmentYear where
  ownershipShare : Markets.Fraction
  firstCFCDate : Date
  companyLast : Date
  lastCFCDate : Date
  daysControlled : Nat
  yearDays : Nat
  earningsPriorPositive : Nat
  currentEarnings : Int
  distributionsForYear : Nat
  firstCategoryAfterDistributions : Nat
  applicableEarningsBeforeControl : Nat
  pastTaxedECI : Nat
  closings : List AssetClosing
  -- Assume proportionate E&P accounts for this class; subject
  -- ownership is actual §958(a) on the last day of CFC status.
  singleClassAllQuartersAndExclusionsVerified : Bool
  deriving Repr, ToJson, FromJson
def ceasesBeforeYearEnd (x : InvestmentYear) := decide (x.lastCFCDate.stamp < x.companyLast.stamp)
def current956 (x : InvestmentYear) : Int :=
  if !ceasesBeforeYearEnd x then x.currentEarnings else
    let n := DRD.ratio x.daysControlled x.yearDays x.currentEarnings.natAbs
    if x.currentEarnings < 0 then -(n:Int) else n
def applicable956 (x : InvestmentYear) :=
  (x.earningsPriorPositive+current956 x-x.distributionsForYear-x.firstCategoryAfterDistributions).toNat
def retainedClosings (x : InvestmentYear) :=
  x.closings.filter (fun p => p.quarter.stamp ≤ x.lastCFCDate.stamp)
def eligibleQuarter (x : InvestmentYear) (q : AssetClosing) :=
  let prior := q.assets.filter (fun p => p.dateAcquired.stamp < x.firstCFCDate.stamp)
  let amount := (q.assets.map domesticValue).sum
  amount-min (prior.map domesticValue).sum x.applicableEarningsBeforeControl
def shareholderQuarters (x : InvestmentYear) :=
  (retainedClosings x).map (fun q => International.weight (eligibleQuarter x q) x.ownershipShare)
def investmentValid (x : InvestmentYear) :=
  let months := x.closings.map (·.quarter.stamp)
  x.singleClassAllQuartersAndExclusionsVerified && x.ownershipShare.valid && x.firstCFCDate.valid &&
    x.companyLast.valid2025 && x.lastCFCDate.valid && x.firstCFCDate.stamp ≤ x.lastCFCDate.stamp &&
    x.lastCFCDate.stamp ≤ x.companyLast.stamp && 0 < x.daysControlled && x.daysControlled ≤ x.yearDays &&
    x.yearDays ≤ 366 && x.applicableEarningsBeforeControl ≤ applicable956 x &&
    !(retainedClosings x).isEmpty && months.length ≤ 4 && months.eraseDups.length == months.length &&
    x.closings.all (fun q => q.quarter.valid && q.quarter.stamp ≤ x.companyLast.stamp &&
      (q.assets.map (·.assignedTaxedECI)).sum ≤ x.pastTaxedECI &&
      q.assets.all (fun p => p.dateAcquired.valid && p.dateAcquired.stamp ≤ q.quarter.stamp &&
        match p.exception with
        | .holdingDeposit z | .outsideDomesticIssuer _ z => z ≤ 10000
        | _ => true))

def servicedDebt (related : Bool) : DomesticInvestment :=
  {kind := .obligation,dateAcquired := ⟨2025,1,1⟩,basisForEarnings := 62000,liability := 9000,
   exception := .outsideDomesticIssuer false 1500,tradeOrServiceReceivableFromRelatedUS := related,
   obligatedUSPerson := true,assignedTaxedECI := 3000}
theorem receivable_retains_only_taxed_eci :
    domesticValue (servicedDebt true) = 50000 ∧ domesticValue (servicedDebt false) = 0 ∧
    domesticValue {servicedDebt false with exception := .outsideDomesticIssuer false 2500} = 50000 :=
  by decide +kernel
end TaxLaw.CorporateEarningsLaw
