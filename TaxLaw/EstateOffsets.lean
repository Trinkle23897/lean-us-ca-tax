import TaxLaw.DomesticEstateTrust
namespace TaxLaw.Succession
open Lean SourceReading
open California (Date)

structure PreGift where
  given : Date
  attributableGiftTaxPaidCentsIncludingBothHalves : Nat
  giftNetInGross : Nat
  deathNetInGross : Nat
  maritalOrCharity : Bool
  deriving Repr, ToJson, FromJson
def olderCredit (t : PreGift) (unifiedNetCents base : Nat) :=
  if t.given.stamp > 19761231 || t.maritalOrCharity then 0 else
  min t.attributableGiftTaxPaidCentsIncludingBothHalves (min unifiedNetCents
    (DRD.ratio (min t.giftNetInGross t.deathNetInGross) base unifiedNetCents))
def oldCredit : Article "US:2012" :=
  ⟨direct (fun q : PreGift × Nat × Nat => q.1.given.valid)
     (fun (t,n,b) => olderCredit t n b)⟩

structure PriorEstate where
  died : Date
  qualifies2056d3 : Bool
  transferorPaidAdjustedCents : Nat
  adjustedTransferorBase : Nat
  netTransferred : Nat
  thisNetTaxWithoutTransferCents : Nat
  deriving Repr, ToJson, FromJson
def agePercent (today : Date) (x : PriorEstate) : Nat :=
  if x.qualifies2056d3 then 100
  else if x.died.stamp > (later today 24).stamp then 0
  else if today.stamp ≤ (later x.died 24).stamp then 100
  else if today.stamp ≤ (later x.died 48).stamp then 80
  else if today.stamp ≤ (later x.died 72).stamp then 60
  else if today.stamp ≤ (later x.died 96).stamp then 40
  else if today.stamp ≤ (later x.died 120).stamp then 20 else 0
def priorCredit (today : Date) (afterCreditsCents : Nat) (x : PriorEstate) :=
  let first := DRD.ratio x.netTransferred x.adjustedTransferorBase x.transferorPaidAdjustedCents
  let second := afterCreditsCents-x.thisNetTaxWithoutTransferCents
  DRD.ratio (agePercent today x) 100 (min first second)
def twoTransfers : Article "US:2013" :=
  ⟨direct (fun q : Date × Nat × PriorEstate => q.1.valid2025 && q.2.2.died.valid &&
        q.2.2.adjustedTransferorBase > 0)
      (fun (a,t,x) => priorCredit a t x)⟩
theorem special_spouse_years (a : Date) (q : PriorEstate) (h : q.qualifies2056d3) :
    agePercent a q = 100 := by simp [agePercent,h]

-- Per levy numerator uses foreign values. Aggregate uses US
-- federal values and excludes applicable marital/charitable amounts.
structure PaidForeign where
  timelyPaidClaimedDocumented : Bool
  foreignCents : Nat
  foreignCountryIncludedSitus : Nat
  amountSubjectThere : Nat
  deriving Repr, ToJson, FromJson
def firstLimit (x : PaidForeign) :=
  if x.timelyPaidClaimedDocumented then
    min x.foreignCents (DRD.ratio x.foreignCountryIncludedSitus x.amountSubjectThere x.foreignCents) else 0
def totalForeign (xs : List PaidForeign) (usTaxCents numerator netGross : Nat) :=
  min (xs.map firstLimit).sum (min usTaxCents (DRD.ratio numerator netGross usTaxCents))
def overseasDeath : Article "US:2014" :=
  ⟨direct (fun _ : List PaidForeign × Nat × Nat × Nat => true)
    (fun (a,b,c,d) => totalForeign a b c d)⟩
def deferredCountry : Article "US:2015" :=
  ⟨direct (fun q : Bool × Nat × Nat × Date × Date × Date => q.1)
    (fun (_,allowedAttributable,attributableTax,paid,claim,extended6163) =>
        paidState extended6163 paid claim (min allowedAttributable attributableTax))⟩
def recoveredTax : Article "US:2016" :=
  ⟨direct (fun q : Nat × Nat × Nat × Nat => q.1 > 0)
    (fun (_,additionalOnDemand,otherwisePreReceiptInterest,paidAbroadInterest) =>
      (true,true,additionalOnDemand,min otherwisePreReceiptInterest paidAbroadInterest))⟩
theorem foreign_two_limits (xs : List PaidForeign) (tax n d : Nat) :
    totalForeign xs tax n d ≤ tax ∧ totalForeign xs tax n d ≤ (xs.map firstLimit).sum := by
  unfold totalForeign; omega
end TaxLaw.Succession
