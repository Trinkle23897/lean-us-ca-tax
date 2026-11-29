import TaxLaw.TimeValue
namespace TaxLaw.Markets
open Lean SourceReading

-- §1237 is a safe harbor against dealer classification by subdivision
-- alone. Failure does not establish ordinary income for the whole gain.
structure LandLot where
  price : Nat
  basis : Nat
  sellingExpenses : Nat
  completeHoldingYears : Nat
  inheritedOrDevised : Bool
  relevantSubstantialImprovementAndEnhancement : Bool
  onlyNecessaryRoadsAndUtilitiesApproved : Bool
  waivedAllBasisAdjustments : Bool
  deriving Repr, ToJson, FromJson
def lotOK (x : LandLot) :=
  (x.inheritedOrDevised || x.completeHoldingYears ≥ 5) &&
   (!x.relevantSubstantialImprovementAndEnhancement ||
      (x.completeHoldingYears ≥ 10 && x.onlyNecessaryRoadsAndUtilitiesApproved && x.waivedAllBasisAdjustments))
def madeByOwner (directRelatedOrBySale lessee taxable government increasedBasis : Bool) :=
  directRelatedOrBySale || (lessee && taxable) || (government && increasedBasis)
def profit (x : LandLot) : Int := (x.price:Int)-x.basis-x.sellingExpenses
def ordinaryTwentieths (x : LandLot) :=
  min (20*(profit x).toNat) (x.price-20*x.sellingExpenses)
structure Tract where
  cCorporation : Bool
  otherPropertyHeldForCustomersThisYear : Bool
  anyPiecePreviouslyDealerOutsideException : Bool
  salesBeforeThisYear : Nat
  completedFiveYearGapBeforeFirstSale : Bool
  lotsThisYear : List LandLot
  deriving Repr, ToJson, FromJson
def safeHarbor (s : Tract) :=
  !s.cCorporation && !s.otherPropertyHeldForCustomersThisYear &&
  !s.anyPiecePreviouslyDealerOutsideException && s.lotsThisYear.all lotOK
def sixth (s : Tract) :=
  decide (6 ≤ (if s.completedFiveYearGapBeforeFirstSale then 0 else s.salesBeforeThisYear)+s.lotsThisYear.length)
def tractIncome (s : Tract) :=
  let ordinary := if sixth s then ((s.lotsThisYear.map ordinaryTwentieths).sum+10)/20 else 0
  let gain := (s.lotsThisYear.map profit).sum
  {categorized true (gain-ordinary) with ordinary := (ordinary:Int)}
def subdivided : Article "US:1237" := ⟨direct safeHarbor tractIncome⟩

theorem only_gain (x : LandLot) (fees : 20*x.sellingExpenses ≥ x.price) :
    ordinaryTwentieths x = 0 := by unfold ordinaryTwentieths; omega
theorem prior_lots_erased (s : Tract) (h : s.completedFiveYearGapBeforeFirstSale) :
    sixth s ↔ 6 ≤ s.lotsThisYear.length := by simp [sixth,h]
theorem tract_conservation (s : Tract) :
    (tractIncome s).net = (s.lotsThisYear.map profit).sum := by
  simp only [tractIncome,Entry.net,categorized]; grind

structure RealEstate where
  personal : Personal.Input
  sales : Tract
  verifiedOneTractNonbusinessNoOtherCharacterAdjustments : Bool
  deriving Repr, ToJson, FromJson
structure LotYear where
  appliesToAllSalesThisYear : Bool
  byReturn : Entry
  owner : Personal.Output
  deriving Repr, ToJson
def subdivide (z : RealEstate) : Except String LotYear := do
  let s := z.sales
  if !z.verifiedOneTractNonbusinessNoOtherCharacterAdjustments || !safeHarbor s || s.lotsThisYear.isEmpty then
    throw "Dealer character not established. Verify one tract, statutory parcel counting, improvement attribution and investment land. Exclude §1231, active trade, installment elections and special state basis."
  let e := tractIncome s
  return ⟨sixth s,e,← passive z.personal (dual e e)⟩
def tractExample (old fee : Nat) (twoThisYear := false) : RealEstate :=
  let t := LandLot.mk 10000 5000 fee 7 false false false false
  ⟨pay 155000,⟨false,false,false,old,false,if twoThisYear then [t,t] else [t]⟩,true⟩
theorem Treasury_examples :
    (tractIncome (tractExample 5 750).sales).capital.long = 4250 ∧
    (tractIncome (tractExample 5 300).sales).ordinary = 200 ∧
    (tractIncome (tractExample 5 300).sales).capital.long = 4500 ∧
    (tractIncome (tractExample 4 300 true).sales).ordinary = 400 := by decide +kernel
end TaxLaw.Markets
