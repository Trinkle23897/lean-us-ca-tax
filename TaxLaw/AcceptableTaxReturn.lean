import TaxLaw.QualifiedPurchases
namespace TaxLaw.GoodsLaw
open Lean
open PurchaseTax (Eligibility FiledUnder Chosen)
deriving instance Repr,ToJson,FromJson for FiledUnder
deriving instance Repr,ToJson,FromJson for Returns.PurchaseClass
deriving instance Repr,ToJson,FromJson for Eligibility
deriving instance Repr,DecidableEq,ToJson for Chosen
-- The class includes the vehicles subject to identification or permanent
-- plate program in (d)(2)(B)(i). The amount is for the entire return.
structure Election where
    item : Eligibility
    salesPrice : Nat
    usedInTrade : Bool
    fullAmount : Nat
    marriedSeparate : Bool
    electHalf : Bool
    reportedOnReturn : Bool
    allItemsReportedAndRemittedInCompliance : Bool
    usedTableAccordingToInstructions : Bool
    deriving Repr,ToJson,FromJson
def point (x : Election) : PurchaseTax.Row := ⟨⟨0,x.salesPrice,0,0,0,0⟩,x.usedInTrade⟩
abbrev Permit (i : Eligibility) :=
    i.original ∧ i.under ≠ .other ∧ 2010 ≤ i.returnYear ∧
    i.payableYear = i.returnYear ∧ i.taxablePurchaseYear = i.returnYear ∧
    i.obligatedToReport ∧ ¬i.salesPermitOrRequiredRegistration ∧ i.purchase = .tangible
structure Consequences where
    mayReportItem : Bool
    tableMaySatisfyItem : Bool
    irrevocablyReported : Option Chosen
    declaredAndUnboundHalfUnits : Option (Nat × Nat)
    deriving DecidableEq,Repr,ToJson
def terms (x : Election) :=
   PurchaseTax.election x.item x.reportedOnReturn x.allItemsReportedAndRemittedInCompliance
      x.usedTableAccordingToInstructions (point x)
def validChoice (x : Election) :=
  x.item.returnYear == 2025 && (!x.electHalf || (x.marriedSeparate && x.item.under == .personal18501))
def electionResult (x : Election) : Option Consequences :=
  if !validChoice x then none else
   let allowed := PurchaseTax.allowed x.item
   some ⟨allowed,allowed && PurchaseTax.table true (point x),terms x,
      if (terms x).isSome then PurchaseTax.splitElection x.marriedSeparate x.electHalf x.fullAmount else none⟩
def TablePermitted (x : Election) := Permit x.item ∧ ¬x.usedInTrade ∧ x.salesPrice < 100000
def Elected (x : Election) (v : Consequences) :=
    validChoice x ∧ Identifies (Permit x.item) v.mayReportItem ∧
       Identifies (TablePermitted x) v.tableMaySatisfyItem ∧
       (if Permit x.item ∧ x.reportedOnReturn then
         v.irrevocablyReported = some ⟨true,true,x.allItemsReportedAndRemittedInCompliance,true,7,
                        x.usedTableAccordingToInstructions && v.tableMaySatisfyItem⟩ ∧
         v.declaredAndUnboundHalfUnits = some (if x.electHalf then (x.fullAmount,x.fullAmount) else (2*x.fullAmount,0))
        else v.irrevocablyReported = none ∧ v.declaredAndUnboundHalfUnits = none)
theorem one_thousand_each (x : Election) (v : Consequences) :
    electionResult x = some v ↔ Elected x v := by
   have ok : PurchaseTax.allowed x.item ↔ Permit x.item := PurchaseTax.election_authority _
   cases v
   simp only [electionResult,Elected,TablePermitted,Identifies,←ok]
   by_cases a : validChoice x
   · have y : x.item.returnYear = 2025 := by simp [validChoice] at a;grind
     have b : x.electHalf → x.marriedSeparate := by simp [validChoice] at a;grind
     cases u : PurchaseTax.allowed x.item <;> cases w : x.reportedOnReturn <;>
         simp [a,terms,u,w,PurchaseTax.election,PurchaseTax.splitElection,PurchaseTax.table,point,y] <;> grind
   · simp [a]
end TaxLaw.GoodsLaw
