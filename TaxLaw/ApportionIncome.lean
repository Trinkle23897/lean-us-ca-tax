import TaxLaw.CompanyChecks
import TaxLaw.SourceReading

namespace TaxLaw.Multistate
open SourceReading Lean
open California.Enterprise (Factor singleSales)

inductive Transaction where
  | usual
  | principal | repurchaseLoan | ownOrTreasuryStock | lawsuit | agentsProperty | taxRecovery
  | pensionReversion | capitalContribution (securitySaleByDealer : Bool) | dischargedDebt
  | unrecognizedInventory | treasuryIntangible (principalTradingBusiness : Bool)
  | intangibleHedgeOfProductPrices
  deriving DecidableEq

def included : Transaction → Bool
  | .usual => true
  | .capitalContribution sales | .treasuryIntangible sales => sales
  | _ => false

structure Activity where
  regularCourse : Bool
  integralPropertyAcquisitionManagementDisposition : Bool
  recognizedOrWouldBeInUS : Bool
  cash : Nat
  marketOtherConsideration : Nat
  costOrBasis : Nat
  kind : Transaction

def business (r : Activity) := r.regularCourse || r.integralPropertyAcquisitionManagementDisposition
def receipts (r : Activity) :=
  if business r && r.recognizedOrWouldBeInUS && included r.kind then r.cash+r.marketOtherConsideration else 0

def businessAndSales : Article "CA:25120" :=
  ⟨direct (fun _ => true) (fun r => (business r,receipts r))⟩

theorem distinct_character (x : Activity) (out : included x.kind = false) :
    receipts x = 0 ∧ business x = business {x with kind := .usual} := by simp [receipts,out,business]

theorem no_cogs (p : Activity) (n : Nat) : receipts {p with costOrBasis := n} = receipts p := rfl

inductive OtherTax where
  | netIncome | franchiseNet | privilege | corporateStock | none
  deriving DecidableEq

def taxableElsewhere (k : OtherTax) (mayTaxNet : Bool) := k != .none || mayTaxNet

def mustAllocate : Article "CA:25121" :=
  ⟨direct (fun p : Bool × Bool => p.1 && p.2) (fun _ => "Allocate nonbusiness and apportion business income")⟩
def anotherState : Article "CA:25122" :=
  ⟨direct (fun _ : OtherTax × Bool => true) (fun p => taxableElsewhere p.1 p.2)⟩

def indicator (yes : Bool) : Factor := if yes then ⟨1,1⟩ else ⟨0,1⟩

inductive Nonbusiness where
  | realRent (propertyHere : Bool)
  | movableRent (physicalDays : Option Factor) (hereAtDelivery notOrganizedOrTaxableWhereUsed : Bool)
  | realGain (propertyHere : Bool)
  | movableGain (situsHere taxableAtSitus : Bool)
  | intangibleGain
  | saleOfPartnership (intangibles totalValue : Nat) (costAtSale previousSales : Factor)
  | portfolioInterestOrDividend
  | patentOrCopyright (utilization : Option Factor) (untaxedOtherUse : Nat)
  deriving Repr, ToJson, FromJson

def controls : Nonbusiness → Nat
  | .realRent .. | .movableRent .. => 25124
  | .portfolioInterestOrDividend => 25126
  | .patentOrCopyright .. => 25127
  | _ => 25125

def allocateKind : Article "CA:25123" :=
  ⟨direct (fun p : Bool × Nonbusiness => !p.1) (fun p => controls p.2)⟩

def partnerFactor (intangibles assets : Nat) (cost periodSales : Factor) :=
  if 2*intangibles > assets then periodSales else cost

/-- For tangible rents the domicile alternative requires neither
    organization nor taxability in the state of use. Patent use
    means production or use in operations. Copyright use means
    the origin of printing/publication. Units of use must be disjoint. -/
def splitIncome (commercialDomicileHere : Bool) : Nonbusiness → Factor
  | .realRent here | .realGain here => indicator here
  | .movableRent days delivery noLink =>
    if commercialDomicileHere && noLink then indicator true else days.getD (indicator delivery)
  | .movableGain here taxed => indicator (here || (commercialDomicileHere && !taxed))
  | .portfolioInterestOrDividend | .intangibleGain => indicator commercialDomicileHere
  | .saleOfPartnership i a c s => partnerFactor i a c s
  | .patentOrCopyright none _ => indicator commercialDomicileHere
  | .patentOrCopyright (some f) outside =>
    ⟨f.here+if commercialDomicileHere then outside else 0, f.total⟩

structure Allocated where
  commercialDomicileHere : Bool
  category : Nonbusiness
  net : Int
  deriving Repr, ToJson, FromJson

def measure (x : Allocated) := splitIncome x.commercialDomicileHere x.category

def validShare (f : Factor) := f.total > 0 && f.here ≤ f.total

def meets (x : Allocated) :=
  validShare (measure x) &&
  match x.category with
  | .saleOfPartnership i a _ _ => a > 0 && i ≤ a
  | .patentOrCopyright (some f) u => f.here + u ≤ f.total
  | _ => true

def allocatedHere (z : Allocated) :=
  if meets z then singleSales z.net (measure z) else none

def allocationRule (k : Nat) := direct (fun z => controls z.category == k && meets z) allocatedHere
def rents : Article "CA:25124" := ⟨allocationRule 25124⟩
def assetSale : Article "CA:25125" := ⟨allocationRule 25125⟩
def dividendPart : Article "CA:25126" := ⟨allocationRule 25126⟩
def royalties : Article "CA:25127" := ⟨allocationRule 25127⟩

theorem at_half (i : Nat) (c s : Factor) : partnerFactor i (2*i) c s = c := by simp [partnerFactor]

def holding (intangible : Nat) : Allocated :=
  ⟨false,.saleOfPartnership intangible 1000000 ⟨300000,500000⟩ ⟨2,10⟩,100000⟩

theorem partnership_switch :
    allocatedHere (holding 500000) = some 60000 ∧ allocatedHere (holding 500001) = some 20000 :=
  by decide +kernel

end TaxLaw.Multistate
