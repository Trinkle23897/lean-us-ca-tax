import TaxLaw.YouthAndAwards
namespace TaxLaw.ReceiptsLaw
open Lean
open Listed
-- One obligation. Both disposition proceeds (or non-sale fair
-- value) and comparison basis exclude interest. Basis is determined
-- without §§75 and 1016(a)(6). Days and anniversary test refer to
-- the acquisition date. 'heldAtYearEnd' is for this same lot.
structure Inventory where
  governmentOrSubdivision : Bool
  interestExcludable : Bool
  primarilyForOrdinarySaleToCustomers : Bool
  noncostInventory : Bool
  saleOrOtherDisposition : Bool
  heldAtYearEnd : Bool
  daysAfterAcquisition : Nat
  firstCallAndMaturityAfterFifthAnniversary : Bool
  proceedsOrFairValue : Nat
  basisBeforeAdjustments : Nat
  disallowedPremium171a2 : Nat
  basisReduction1016a5 : Nat
  opening : Nat
  purchases : Nat
  closing : Nat
  deriving Repr,ToJson,FromJson
def obligation (x : Inventory) : Bond :=
 ⟨x.governmentOrSubdivision && x.interestExcludable && x.primarilyForOrdinarySaleToCustomers,
   x.noncostInventory,x.saleOrOtherDisposition,x.heldAtYearEnd,x.daysAfterAcquisition ≤ 30,
   x.firstCallAndMaturityAfterFifthAnniversary,x.basisBeforeAdjustments < x.proceedsOrFairValue,
   x.disallowedPremium171a2,x.basisReduction1016a5⟩
def yearOfBond (x : Inventory) : Option (Int × Nat) :=
 let y := obligation x
 let (cost,basis) := if y.governmentExcludableDealerInventory then reduction y else (0,0)
 if x.saleOrOtherDisposition == x.heldAtYearEnd then none
 else some ((x.opening:Int)+x.purchases-x.closing-cost,basis)
def Adjustments75 (x : Inventory) (v : Int × Nat) : Prop :=
 let later := x.firstCallAndMaturityAfterFifthAnniversary
 let skip := x.saleOrOtherDisposition ∧ (x.daysAfterAcquisition ≤ 30 ∨ later) ∧
    x.proceedsOrFairValue > x.basisBeforeAdjustments
 let use := x.governmentOrSubdivision ∧ x.interestExcludable ∧ x.primarilyForOrdinarySaleToCustomers ∧ ¬skip
 x.saleOrOtherDisposition ≠ x.heldAtYearEnd ∧
 (v.2 = if use ∧ ¬x.noncostInventory ∧ x.saleOrOtherDisposition then x.basisReduction1016a5 else 0) ∧
 (v.1 + x.closing + (if use ∧ x.noncostInventory ∧ (¬later ∨ x.saleOrOtherDisposition) then
    (if later then x.basisReduction1016a5 else x.disallowedPremium171a2) else 0 : Nat)
       = (x.opening:Int)+x.purchases)

set_option maxHeartbeats 1300000 in
theorem cost_or_basis (x : Inventory) (v : Int × Nat) :
 yearOfBond x = some v ↔ Adjustments75 x v := by
 cases v
 simp [yearOfBond,obligation,Adjustments75,reduction,excepted,premium]
 grind (splits := 18)
def bondSale (days : Nat) : Inventory :=
 ⟨true,true,true,true,true,false,days,false,12000,11000,340,700,81000,29000,50000⟩
-- §24272 Chapter 2 includes interest on every class of bond.
def chapterTwo (x : Bool × List Nat) := if x.1 then some x.2.sum else none
theorem every_bond (x : Bool × List Nat) (v : Nat) :
 chapterTwo x = some v ↔ x.1 ∧ v=x.2.sum := by
 simp [chapterTwo];grind
-- §24271 uses Part 10 for the two specifically enumerated interests.
-- Supply the other items after their own law has been applied.
structure CorporateShare where
  remaining : List Definitions.Receipt61
  partnershipsUnderPart10 : List Int
  estatesAndTrustsUnderPart10 : List Int
  deriving Repr,ToJson,FromJson
def corporation61 (x : CorporateShare) :=
 (ParentLaw.grossIncome x.remaining).map fun u =>
    (u:Int)+x.partnershipsUnderPart10.sum+x.estatesAndTrustsUnderPart10.sum
theorem shares_under_part10 (x : CorporateShare) (v : Int) :
 corporation61 x = some v ↔
 (∀ i ∈ x.remaining, i.exclusionByOtherProvision ≤ i.amount) ∧
 v - x.estatesAndTrustsUnderPart10.sum - x.partnershipsUnderPart10.sum =
   (x.remaining.map (fun i => if i.incomeEstablished then i.amount-i.exclusionByOtherProvision else 0)).sum := by
 unfold corporation61
 cases h : ParentLaw.grossIncome x.remaining
 · rw [ParentLaw.grossIncome] at h; simp at h; simp;grind
 · rename_i n
   have q := (ParentLaw.including_unlisted x.remaining n).1 h
   simp;grind
end TaxLaw.ReceiptsLaw
