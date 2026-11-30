import TaxLaw.BondsAndPrepayments
namespace TaxLaw.EntityIncomeLaw
open Lean
open Accounts (Publisher Copy History)

def reviewedCopy (p : Copy) :=
    p.returnedOrSatisfactoryEvidence.valid && p.priceAdjustmentAgreed.valid &&
    p.returnedOrSatisfactoryEvidence.stamp>20251231 && p.priceAdjustmentAgreed.stamp>20251231 &&
    !p.shorterCutoff.any (fun d => !d.valid || d.stamp ≤ 20251231 || d.stamp>Accounts.returnEnd p)

def saleAdjustment (p : Copy) :=
   if reviewedCopy p then some (Accounts.excluded p) else none

/-- Returned goods or prescribed proof of permanent nonresale in
    hand at cutoff. A repurchase counts as a price adjustment. -/
theorem adjustment_by_class (s : Copy) (n : Nat) :
   saleAdjustment s=some n ↔ reviewedCopy s ∧
    let due := Accounts.returnEnd s
    let valid := s.accrualAndEffectiveClassElection ∧ s.obligationAtSaleForUnsold ∧
      s.returnedOrSatisfactoryEvidence.stamp ≤ due ∧ s.priceAdjustmentAgreed.stamp ≤ due
    (¬valid ∧ n=0) ∨ (valid ∧ n=min s.adjustedForFailure s.contractual) := by
    simp [saleAdjustment,Accounts.excluded,Accounts.qualified]; grind

structure Inventory where
   paperbackOrRecord : Bool
   effectiveElectionSeparateTrade : Bool
   threeYearsBack : Nat
   twoYearsBack : Nat
   oneYearBack : Nat
   subsequentOpening : Option Nat
   currentExclusion : Nat
   nonrecognitionTransactionRequiresRegulations : Bool
   deriving Repr,ToJson,FromJson

def inventoryStart (x : Inventory) :=
    max x.threeYearsBack (max x.twoYearsBack x.oneYearBack)
def inventoryValid (p : Inventory) :=
    p.paperbackOrRecord && p.effectiveElectionSeparateTrade &&
      !p.nonrecognitionTransactionRequiresRegulations &&
       !p.subsequentOpening.any (·>inventoryStart p)

def inventoryMovement (p : Inventory) :=
    let i := inventoryStart p
    if inventoryValid p then
     some (Accounts.movement p.currentExclusion
      ⟨i,p.subsequentOpening.getD i,p.oneYearBack,p.subsequentOpening.isNone⟩)
    else none

theorem suspense_for_paperbacks (p : Inventory) (v : Nat × Int) :
    inventoryMovement p=some v ↔ inventoryValid p ∧
      v.1=min p.currentExclusion (inventoryStart p) ∧
      v.2+(p.subsequentOpening.getD p.oneYearBack : Nat)=v.1 := by
    rcases v with ⟨_,_⟩
    cases h : p.subsequentOpening <;>
      simp [inventoryMovement,inventoryStart,Accounts.movement,h] <;> grind

def magazineExample (day : Nat) := (Accounts.booksCase false day).sale
def paperbackInventory (opening : Option Nat) : Inventory :=
   ⟨true,true,9000,12000,10000,opening,11500,false⟩
end TaxLaw.EntityIncomeLaw
