import TaxLaw.BusinessAppraisal
namespace TaxLaw.Parcel
open SourceReading Procedure Merchants Lean
structure ParcelLine where
  priceShareDollars : Nat
  treatedReal : Bool
  exemptHere : Bool
  estimatedTaxableDollars : Nat
  deriving DecidableEq, Repr, ToJson
def portion (q : Portfolio) (item : Part × Nat) : ParcelLine :=
  let sale := allocated q item.2
  let landed := isParcel item.1
  let clear := exemptAsset item.1
  -- For taxable personal property use the assessor's independent value.
  ⟨sale,landed,clear, if clear then 0 else if landed && !q.preponderanceRebutsPrice then sale else item.2⟩
theorem unassessed (p : Portfolio) (x : Part) (v : Nat) (yes : exemptAsset x) :
    (portion p (x,v)).estimatedTaxableDollars = 0 := by simp [portion,yes]
theorem purchase_distribution (xs : List (Part × Nat)) (dollars : Nat) :
    (xs.map (fun i => dollars*i.2)).sum = dollars*(xs.map Prod.snd).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons,List.sum_cons,ih,Nat.mul_add]
structure Appraised where
  purchasePresumptionAttaches : Bool
  useRealPrice : Bool
  shares : List ParcelLine
  combinedTaxableDollars : Nat
  basicTaxOnlyCents : Nat
  deriving DecidableEq, Repr, ToJson
def assign (q : Portfolio) : Except String Appraised := do
  let xs := q.independentlyAppraisedAmounts
  if !q.multipleParcelsOtherRulesAndIntangiblesSeparated || portfolioValue q == 0 ||
      (xs.filter (fun (k,_) => isParcel k)).length < 2 ||
      xs.any (fun (_,n) => (q.statutoryPurchaseDollars*n)%portfolioValue q != 0) then
    throw "Check at least two acquired parcels, assessed other assets, statutory consideration, price findings, exemptions and exact whole dollars."
  let amounts := xs.map (portion q)
  let value := (amounts.map ParcelLine.estimatedTaxableDollars).sum
  return ⟨presumed q,!q.preponderanceRebutsPrice,amounts,value,value⟩
def mixed (rented rebut : Bool) : Portfolio :=
  ⟨true,true,rebut,9000000,[(.acquiredParcel,4000000),(.acquiredParcel,3000000),
    (.enterpriseIntangible,2000000),(.goods ⟨true,false,false,rented,true,false,false,false⟩,1000000)],true⟩
end TaxLaw.Parcel
