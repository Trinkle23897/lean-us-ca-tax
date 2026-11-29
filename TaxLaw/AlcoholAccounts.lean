import TaxLaw.BeverageSales
namespace TaxLaw.DrinkTaxes
open SourceReading Procedure Merchants Lean
structure SalesAccount where
  us : Shipment
  state : StateKind
  baseTaxableSeller : Bool
  surtaxSeller : Bool
  stateExemption : Bool
  separatelyConfirmedClassificationMeasurementEntitlementAnd2025TaxableEvents : Bool
  deriving Repr, ToJson, FromJson
def sales (q : SalesAccount) : Sale :=
 ⟨q.baseTaxableSeller,q.surtaxSeller,q.stateExemption,q.state,q.us.alcoholBps,q.us.wineGallons⟩
structure DoubleTax where
  federalFirstDueCents : Nat
  candidateLaterCBMARefundCents : Nat
  federalNetCents : Nat
  stateBaseCents : Nat
  stateSurtaxCents : Nat
  combinedAtFirstCents : Nat
  combinedAfterReliefCents : Nat
  deriving Repr,DecidableEq,ToJson
def account (x : SalesAccount) : DoubleTax :=
 let (n,d) := netCharge x.us
 let first := if x.us.reduction == .electedImportAssigned then original x.us/d else n/d
 let ca := sales x
 ⟨first, first-n/d, n/d,ordinaryTax ca,extraTax ca,first+aggregate ca,n/d+aggregate ca⟩
theorem claim_conserves (x : SalesAccount) :
  (account x).combinedAfterReliefCents+(account x).candidateLaterCBMARefundCents=(account x).combinedAtFirstCents := by
 have k : (netCharge x.us).1/(netCharge x.us).2 ≤ original x.us/(netCharge x.us).2 :=
  Nat.div_le_div_right (Nat.sub_le _ _)
 simp only [account,netCharge] at *
 split <;> omega
def consistent (s : Shipment) :=
  s.alcoholBps≥50 && s.alcoholBps≤10000 && (!isWine s.kind || s.alcoholBps≤2400) &&
  (s.kind != TaxedKind.cider || s.alcoholBps<850) &&
  (s.kind != TaxedKind.beer || s.reduction != Relief.domesticEligible ||
    (s.domesticBrewerAnnualOutputBarrels>0 &&
     31*s.statutoryUnitsConsumedBefore+s.wineGallons≤31*s.domesticBrewerAnnualOutputBarrels))
def combined (x : SalesAccount) : Except String DoubleTax :=
 let (n,d) := netCharge x.us
 if !x.separatelyConfirmedClassificationMeasurementEntitlementAnd2025TaxableEvents ||
    !consistent x.us || n % d != 0 ||
    (x.us.reduction == .electedImportAssigned && original x.us % d != 0) then
   .error "Verify classification, seller, annual quantity, election and credited range. Review allocation, content credits, tolerances, fractional cents and unverified exemptions separately."
 else .ok (account x)
def distilled (strength : Nat) (imported : Bool) : SalesAccount :=
 let kind := if imported then Relief.electedImportAssigned else .domesticEligible
 ⟨⟨.distillate,1000,strength,0,kind,99500⟩,.distilled,true,true,false,true⟩
def beerLimit (annual : Nat) : SalesAccount :=
 ⟨⟨.beer,62,500,annual,.domesticEligible,59999⟩,.beer,true,true,false,true⟩
def still (abv : Nat) : SalesAccount :=
 ⟨⟨.quietWine,10,abv,0,.domesticEligible,29995⟩,.still,true,true,false,true⟩
def sparkling (cider : Bool) : SalesAccount :=
 let k := if cider then TaxedKind.cider else .sparkling
 let ca := if cider then StateKind.sparklingHardCider else .sparklingOtherThanHardCider
 ⟨⟨k,10,800,0,.domesticEligible,29995⟩,ca,true,true,false,true⟩
end TaxLaw.DrinkTaxes
