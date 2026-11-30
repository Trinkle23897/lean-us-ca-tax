import TaxLaw.TrustForeclosureAndOwners

namespace TaxLaw.CorporateEarningsLaw
open Lean (FromJson ToJson)
open Funds

/-- Relevant volumes exclude sales of foreclosure property and §1033
    transactions. A timber test describes a separate property; the
    annual inventory return evaluates just the ordinary house sale. -/
structure TimberProperty where
  producedTimber : Bool := false
  sale : Disposal := (soldHouse 7).realPropertyInventorySale
  operatingCapitalized : Nat := 0
  otherCapitalized : Nat := 0
  independentOrTRSMarketing : Bool := false
  profitPrice : Bool := false
  deriving Repr, ToJson, FromJson

def directTurn (p : Proportion) := p.assetsStart > 0 && 10*p.sold <= p.assetsStart
def averagedTurn (p : Proportion) :=
  p.assetsStart > 0 && 5*p.sold <= p.assetsStart &&
    p.assetsAtThreeStarts > 0 && 10*p.soldThreeYears <= p.assetsAtThreeStarts

def timberProtected (x : TimberProperty) :=
  let s := x.sale
  x.producedTimber && s.heldMonths >= 24 && s.sellingPrice > 0 &&
    10*x.operatingCapitalized <= 3*s.sellingPrice && 20*x.otherCapitalized <= s.sellingPrice &&
    (s.nonexceptedSales <= 7 ||
      (x.independentOrTRSMarketing && (turnover s.adjustedBasis || turnover s.fmv))) &&
    !x.profitPrice

/-- Single service and §482 allocation. For a partly comparable
    third-party price separate the comparable portion first. -/
structure RentAllocation where
  reduction : Nat := 0
  within856TenantServiceThreshold : Bool := false
  significantUnrelatedServices : Bool := false
  chargesComparable : Bool := false
  comparableRentsBP : Nat := 0
  separatelyStated : Bool := false
  serviceGross : Nat := 0
  serviceDirectCost : Nat := 0
  rentWaiver : Bool := false
  decreasedDeductionsOtherThanRents : Nat := 0
  interestDeducted : Nat := 0
  commercialInterest : Nat := 0
  increasedNetNontenantServices : Nat := 0
  deriving Repr, ToJson, FromJson

def assessedRents (q : RentAllocation) :=
  if q.within856TenantServiceThreshold || q.rentWaiver ||
    (q.significantUnrelatedServices && q.chargesComparable) ||
    (q.comparableRentsBP >= 2500 && q.separatelyStated) ||
    2*q.serviceGross >= 3*q.serviceDirectCost
  then 0 else q.reduction

def redeterminedCharge (x : RentAllocation) :=
  assessedRents x + x.decreasedDeductionsOtherThanRents +
    (x.interestDeducted - x.commercialInterest) + x.increasedNetNontenantServices

def realtySaleRows (taxable : Bool) (s : Disposal) (y : TimberProperty) (x : RentAllocation) : List Finding :=
  let rule := instructionIf true
  let timber := instructionIf y.producedTimber
  let t := y.sale
  let penalty := taxable && prohibited s
  let volume := s.nonexceptedSales <= 7 || turnover s.fmv || turnover s.adjustedBasis
  [amountIf penalty s.gain ++ instructionIf penalty "Federal prohibited-transaction charge at 100 percent.",
   rule "Use separate computation of net income by transaction.",
   amountIf penalty s.gain ++ instructionIf penalty "Include §988 gain and deduct directly connected expenses including FX loss.",
   rule "Drop all items from loss transactions.",
   instructionIf s.dealerRealtyNotForeclosure "Test §1221(a)(1) property other than foreclosure property.",
   instructionIf (protectedSale s) "Real-estate-asset safe harbor.",
   countIf (s.heldMonths >= 24) s.heldMonths,
   amountIf (10*s.basisExpendituresTwoYears <= 3*s.sellingPrice) s.basisExpendituresTwoYears,
   countIf true s.nonexceptedSales ++ instructionIf volume "Meet seven-sale test or basis or FMV turnover after foreclosure and §1033 exceptions.",
   instructionIf s.rentalHoldingRequirementMetOrExcepted "Hold land or improvements for rental production two years unless foreclosure or lease termination exception applies.",
   instructionIf (s.nonexceptedSales > 7 && s.independentOrTaxableSubMarketingDevelopment) "Substantially all marketing and development by independent contractor yielding no income to REIT or by TRS.",
   instructionIf (timberProtected y) "Timber safe harbor.",
   countIf y.producedTimber t.heldMonths,
   timber "Count preceding two years’ trust and partner expenditures.",
   timber "Capitalized in the basis.",
   timber "Directly connected with timber operation.",
   amountIf y.producedTimber y.operatingCapitalized ++ instructionIf (y.producedTimber && 10*y.operatingCapitalized <= 3*t.sellingPrice) "Within 30 percent.",
   timber "Measure other expenditures for the same two years.",
   timber "Capitalized in the basis.",
   timber "Unconnected with timber operation.",
   amountIf y.producedTimber y.otherCapitalized ++ instructionIf (y.producedTimber && 20*y.otherCapitalized <= t.sellingPrice) "Within five percent.",
   countIf (y.producedTimber && t.nonexceptedSales <= 7) t.nonexceptedSales,
   instructionIf (y.producedTimber && directTurn t.adjustedBasis) "Ten percent basis test.",
   instructionIf (y.producedTimber && directTurn t.fmv) "Ten percent market value test.",
   instructionIf (y.producedTimber && averagedTurn t.adjustedBasis) "Twenty percent basis with three-year ten percent cap.",
   instructionIf (y.producedTimber && averagedTurn t.fmv) "Twenty percent market value with three-year ten percent cap.",
   instructionIf (y.producedTimber && t.nonexceptedSales > 7 && y.independentOrTRSMarketing) "Qualified independent contractor or TRS performs substantially all marketing.",
   instructionIf (y.producedTimber && !y.profitPrice) "Sale price independent of income and profits.",
   rule "Apply special counting rules to either safe harbor.",
   rule "Tack holding period of secured loan or terminated lease.",
   rule "Include mortgagor or lessee expenditures after default became imminent.",
   rule "Disregard expenditures preserving foreclosure status.",
   rule "Exclude spending solely for government mandates or casualty restoration.",
   rule "Exclude loan advances.",
   rule "Bundle properties sold to one buyer in a single transaction.",
   rule "Disregard transactions below $10,000 net price in defining sales.",
   rule "Test dealer-property status independently of safe harbor.",
   ratioIf true s.adjustedBasis.soldThreeYears s.adjustedBasis.assetsAtThreeStarts,
   amountIf true s.adjustedBasis.soldThreeYears ++ rule "Exclude foreclosure and §1033 disposals. Determine basis for E&P.",
   amountIf true s.adjustedBasis.assetsAtThreeStarts,
   ratioIf true s.fmv.soldThreeYears s.fmv.assetsAtThreeStarts,
   amountIf true s.fmv.soldThreeYears ++ rule "Exclude foreclosure and §1033 disposals.",
   amountIf true s.fmv.assetsAtThreeStarts,
   rule "Legacy sales qualifying under the specified pre-2008 timber rules receive investment or business treatment throughout this subtitle.",
   rule "Termination date under §856(c)(10).",
   amountIf taxable (redeterminedCharge x),
   amountIf true (assessedRents x),
   instructionIf x.within856TenantServiceThreshold "Service amount within statutory one percent threshold.",
   rule "Third-party service exception requires both tests.",
   instructionIf x.significantUnrelatedServices "Significant similar services for unrelated non-tenants.",
   instructionIf x.chargesComparable "Comparable service charges.",
   rule "Separate-charge exception requires both tests.",
   instructionIf (x.comparableRentsBP >= 2500) "Comparable rents paid by nonrecipients leasing at least a quarter of net space.",
   instructionIf x.separatelyStated "Separately stated service charge.",
   instructionIf (2*x.serviceGross >= 3*x.serviceDirectCost) "Service revenue at least 150 percent of direct cost.",
   instructionIf x.rentWaiver "Treasury accepts arm’s length rents and waives charge.",
   amountIf true x.decreasedDeductionsOtherThanRents,
   amountIf true (x.interestDeducted-x.commercialInterest),
   amountIf true x.increasedNetNontenantServices,
   rule "Exclude tenant services and allocable costs from redetermined TRS service income.",
   rule "Substitute for §482 distributions, apportionments and allocations.",
   rule "Apply Treasury rules or reasonable allocation methods pending regulations."]

def timberCapitalized (n : Nat) : TimberProperty :=
  { producedTimber := true, operatingCapitalized := 75000, otherCapitalized := n }

theorem two_separate_caps_on_timber_property :
    timberProtected (timberCapitalized 12500) = true ∧
    timberProtected (timberCapitalized 12501) = false := by decide +kernel

def statedCharge (space : Nat) : RentAllocation :=
  { reduction := 3600, comparableRentsBP := space, separatelyStated := true,
    serviceGross := 700, serviceDirectCost := 500, interestDeducted := 580, commercialInterest := 400 }

theorem comparable_space_exception_leaves_interest_charge :
    redeterminedCharge (statedCharge 2499) = 3780 ∧
    redeterminedCharge (statedCharge 2500) = 180 := by decide +kernel
end TaxLaw.CorporateEarningsLaw
