import TaxLaw.RollTaxes
namespace TaxLaw.TobaccoLaw
open SourceReading Procedure Merchants Lean
structure Electronic where
  aerosolDeliverableNicotineSubstance : Bool
  deliveryDeviceOrOperatingPartWithNicotineLiquid : Bool
  fdaApprovedAndMarketedAndSoldSolelyForApprovedTherapy : Bool
  deriving ToJson, FromJson, Repr
def product (q : Electronic) :=
 (q.aerosolDeliverableNicotineSubstance || q.deliveryDeviceOrOperatingPartWithNicotineLiquid) &&
 !q.fdaApprovedAndMarketedAndSoldSolelyForApprovedTherapy
structure Checkout where
  kind : Electronic
  day : Date
  retailSale : Bool
  retailerHere : Bool
  shippedHere : Bool
  useHereEstablished : Option Bool
  salesPriceCents : Nat
  salesOrUseTaxDue : Bool
  location : California.Sales.Location
  unrefundedErroneouslyCollectedCents : Nat
  deriving ToJson, FromJson, Repr
def presumption (q : Checkout) := q.retailerHere || q.shippedHere
def collect (q : Checkout) : Option Bool :=
 if q.retailSale && product q.kind then
  q.useHereEstablished.orElse (fun _ => if presumption q then some true else none)
 else some false
theorem rebuttal (q : Checkout) (h : q.useHereEstablished = some false) :
 collect q = some false := by simp [collect,h]
theorem no_inferred_exemption (q : Checkout) (p : q.retailSale && product q.kind)
 (h : q.useHereEstablished = none) (s : presumption q = false) : collect q = none := by
  simp [collect,p,h,s]
/-- Tax, maximum retention and minimum remittance in units of 1/800 cent.
    No retailer compensation on excess collections. Final return rounding external. -/
structure SplitTax where
  salesCents : Nat
  exciseUnits : Nat
  maxRetainUnits : Nat
  minimumRemitUnits : Nat
  separatelyStateExcise : Bool
  deriving DecidableEq, Repr, ToJson
def parts (q : Checkout) (ppm : Nat) (applies : Bool) : SplitTax :=
 let base := if applies then q.salesPriceCents else 0
 ⟨if q.salesOrUseTaxDue then California.Sales.gross q.salesPriceCents 0 ppm else 0,
   base*100,base,base*99 + q.unrefundedErroneouslyCollectedCents*800,
   q.retailSale && product q.kind⟩
theorem same_sales_base (q : Checkout) (rate : Nat) :
 (parts q rate true).salesCents = (parts q rate false).salesCents := rfl
theorem all_excess_due (q : Checkout) (rate : Nat) (liable : Bool) :
 let s := parts q rate liable
 s.minimumRemitUnits+s.maxRetainUnits = s.exciseUnits+800*q.unrefundedErroneouslyCollectedCents := by
   simp only [parts]; omega
def retailTotal (q : Checkout) : Option SplitTax := do
 if !q.day.valid2025 then none else
 let ok ← collect q
 let ppm ← if q.salesOrUseTaxDue then California.Sales.locationRate q.day q.location else some 0
 return parts q ppm ok
def retailLot (eligible : Bool) (established : Option Bool) : Checkout :=
 ⟨⟨false,eligible,false⟩,⟨2025,6,30⟩,true,true,false,established,8000,true,.verifiedAllIn 72500,0⟩
def maySuspend (p : Bool × Bool × Nat × Bool × Bool × Bool) :=
 let (hearing,properWrittenNotice,days,breach,sellerPermitSuspendedOrRevoked,licenseSuspendedOrRevoked) := p
 hearing && properWrittenNotice && days≥10 && (breach || sellerPermitSuspendedOrRevoked || licenseSuspendedOrRevoked)
def fundShares (q : Bool × Nat) : Option (List Nat) :=
 if !q.1 then none else
 let n := q.2
 some [180*n,120*n,336*n,144*n,50*n,70*n,100*n]
theorem loan_priority (n : Nat) : fundShares (false,n) = none ∧
 ((fundShares (true,n)).getD []).sum = 1000*n := by simp [fundShares]; omega
def hopeTitle : Article "CA:31000" :=
  ⟨onFacts (fun withinArticle : Bool => if withinArticle then some "Healthy Outcomes and Prevention Education (HOPE) Act" else none)⟩
def electronic : Article "CA:31001" :=
  ⟨checked (fun _ : Electronic => true) (fun q => q.fdaApprovedAndMarketedAndSoldSolelyForApprovedTherapy)
    (fun q => q.aerosolDeliverableNicotineSubstance || q.deliveryDeviceOrOperatingPartWithNicotineLiquid)
    (fun _ => false) product (by intros; simp [product]; grind)⟩
def electronicLevy : Article "CA:31002" :=
  ⟨onFacts retailTotal⟩
def receipt : Article "CA:31003" :=
  ⟨direct (fun q : Checkout => q.retailSale && product q.kind) (fun _ => "Separately identify California Electronic Cigarette Excise Tax and amount paid on receipt or document.")⟩
def suspension : Article "CA:31004" :=
  ⟨onFacts maySuspend⟩
def distribution : Article "CA:31005" :=
  ⟨onFacts fundShares⟩
def hopeReport : Article "CA:31008" :=
  ⟨onFacts (fun p : Date × Bool × Bool =>
   let (submitted,includesStatutoryComparisonFor2022And2023,toAllFourCommittees) := p
   submitted.valid && submitted.stamp≤20240701 && includesStatutoryComparisonFor2022And2023 && toAllFourCommittees)⟩
end TaxLaw.TobaccoLaw
