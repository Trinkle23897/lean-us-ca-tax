import TaxLaw.CarrierAllowances
namespace TaxLaw.StateCreditLaw
open Lean
open Incentives (Gift wholesale foodExample Allowed grant)

structure FoodMonth where
  yearBeginning : Nat
  donor : Gift
  otherGradesSoldSameMonth : Bool
  claimed : Bool
  taxCapacity : Nat
  receipt : Receipt
  deriving Repr,ToJson,FromJson

def StatutoryGift (x : FoodMonth) : Prop :=
   let g := x.donor
   2017≤x.yearBeginning ∧ x.yearBeginning<2032 ∧ g.titleConforms ∧ g.foodBankHere ∧
   g.item≠.other ∧ (g.plantManageHarvest ∨ (g.otherwiseGrowsRaisesHarvestsPacksProcesses ∧ ¬g.retailer))
   deriving Decidable

/-- The statutory fallback requires no sales of the item, not simply
    an absence of like-grade sales. A mixed record requires review. -/
def sameMonth (x : FoodMonth) : Option (Nat × Nat) :=
   if x.donor.similarSales.isEmpty && x.otherGradesSoldSameMonth then none else wholesale x.donor

def WeightedPrice (x : FoodMonth) (v : Nat × Nat) : Prop :=
   let g := x.donor
   (g.similarSales=[] ∧ ¬x.otherGradesSoldSameMonth ∧
    ∃ p, g.usdaSameGradeNearbyCents=some p ∧ v=(p*g.declaredUnits,1)) ∨
   (g.similarSales≠[] ∧ (∀ z ∈ g.similarSales, z.units>0) ∧
     v=(g.declaredUnits*(g.similarSales.map (·.totalReceiptsCents)).sum,
        (g.similarSales.map (·.units)).sum))

theorem signed_month_price (x : FoodMonth) (v : Nat × Nat) :
    sameMonth x=some v ↔ WeightedPrice x v := by
  by_cases h : x.donor.similarSales=[] <;>
    simp [sameMonth,wholesale,WeightedPrice,h,Option.map_eq_some_iff] <;> grind

structure FoodPosted where
  beforeCapacity : Allowed
  current : Posting
  documents : RequiredReceipt
  deriving DecidableEq,Repr,ToJson

def foodEntry (x : FoodMonth) (n : Nat) : FoodPosted :=
   let a := grant n (some 7) n
   ⟨a,post a x.taxCapacity 0,requireReceipt false (decide (StatutoryGift x)) x.receipt⟩

def takeFood (x : FoodMonth) := x.claimed && x.donor.timelyOriginal && decide (StatutoryGift x)
def foodCalculation (x : FoodMonth) : Option FoodPosted :=
   if (2017≤x.yearBeginning && x.yearBeginning<2020) ||
      !x.donor.eligibilityAndValuationSourceReviewed then none
   else if takeFood x then
      (sameMonth x).map (fun q => foodEntry x (DRD.ratio 15 (10000*q.2) q.1))
   else some (foodEntry x 0)

theorem gift_and_addback (x : FoodMonth) (v : FoodPosted) :
    foodCalculation x=some v ↔
     (x.yearBeginning<2017 ∨ 2020≤x.yearBeginning) ∧ x.donor.eligibilityAndValuationSourceReviewed ∧
     ((x.claimed ∧ x.donor.timelyOriginal ∧ StatutoryGift x ∧
       ∃ q, WeightedPrice x q ∧ v=foodEntry x (DRD.ratio 15 (10000*q.2) q.1)) ∨
      ((¬x.claimed ∨ ¬x.donor.timelyOriginal ∨ ¬StatutoryGift x) ∧ v=foodEntry x 0)) := by
  simp only [foodCalculation,←signed_month_price]
  cases h : sameMonth x <;> simp [takeFood] <;> grind

structure FoodReport where
  bothCreditsUnderGov9795 : Bool
  legislativeDueDate : Option Nat
  includeValueCountyMonth : Bool
  repealDate : Nat
  deriving DecidableEq,Repr,ToJson

def utilization (yr : Nat) : FoodReport :=
  if 2019 ≤ yr && yr < 2031 then ⟨true,some (yr*10000+1201),true,20321201⟩
  else ⟨false,none,false,20321201⟩

theorem utilization_due (yr : Nat) (v : FoodReport) :
    some (utilization yr)=some v ↔
     (2019≤yr ∧ yr≤2030 ∧ v=⟨true,some (yr*10000+1201),true,20321201⟩) ∨
     ((yr<2019 ∨ 2030<yr) ∧ v=⟨false,none,false,20321201⟩) := by
  simp [utilization];grind

def foodMonth (own retail mixed : Bool) : FoodMonth :=
  ⟨2025,foodExample own retail,mixed,true,800,⟨true,certificateItems false,false⟩⟩
end TaxLaw.StateCreditLaw
