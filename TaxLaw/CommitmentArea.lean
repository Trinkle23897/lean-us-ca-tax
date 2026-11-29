import TaxLaw.MortgagePriceBook
namespace TaxLaw.FinancingLaw
open Lean
-- 2025 commitments or earlier purchases. Rules for a revised
-- FHA limit, superior price data and individual rulings are separate.
structure DatedMortgage where
 committed : Date
 purchased? : Option Date
 bondSoldOrCertificateAuthorityExchanged : Date
 selected2024Table : Bool
 deriving Repr,ToJson,FromJson
def asOf (x : DatedMortgage) :=
 min x.committed.stamp ((x.purchased?.getD x.committed).stamp)
def chosenVersion (x : DatedMortgage) : Option Nat :=
 let old:=asOf x<20250416
 let grace:=x.bondSoldOrCertificateAuthorityExchanged.stamp<20250516 && x.committed.stamp≤20250615
 if !x.committed.valid || !x.bondSoldOrCertificateAuthorityExchanged.valid || !x.purchased?.all California.Date.valid ||
    asOf x<20250101 || asOf x>20251231 then none
 else if x.selected2024Table then if old || grace then some 2024 else none
 else if old then none else some 2025
theorem elections_during_overlap (x : DatedMortgage) (v : Nat) :
 chosenVersion x=some v ↔
 x.committed.valid ∧ x.bondSoldOrCertificateAuthorityExchanged.valid ∧
 (∀ d, x.purchased?=some d → d.valid) ∧
 asOf x≥20250101 ∧ asOf x≤20251231 ∧
 ((v=2024 ∧ x.selected2024Table ∧
   (asOf x≤20250415 ∨ (x.committed.stamp≤20250615 ∧ x.bondSoldOrCertificateAuthorityExchanged.stamp≤20250515))) ∨
  (v=2025 ∧ ¬x.selected2024Table ∧ asOf x≥20250416)) := by
 cases h:x.purchased? <;> simp [chosenVersion,h] <;> grind

structure Locality where
 stateSlashIRSArea : String
 otherAreasClassificationVerified : Bool
 units : Nat
 deriving Repr,ToJson,FromJson
def entries (t : SafeTable) (key : String) :=
 (t.areas.filter fun c=>c.1.contains key).map Prod.snd
def vectorAt (t : SafeTable) (q : Locality) : Option (List Nat) :=
 match entries t q.stateSlashIRSArea with
 | [] => if q.otherAreasClassificationVerified then some t.other else none
 | [r] => if q.otherAreasClassificationVerified then none else some r
 | _ => none
theorem only_confirmed_region (t : SafeTable) (q : Locality) (row : List Nat) :
 vectorAt t q=some row ↔
 (entries t q.stateSlashIRSArea=[row] ∧ ¬q.otherAreasClassificationVerified) ∨
 (entries t q.stateSlashIRSArea=[] ∧ q.otherAreasClassificationVerified ∧ row=t.other) := by
 unfold vectorAt;split <;> grind
def book (year : Nat) := if year=2025 then areas2025 else areas2024
structure PriceReport where
 vintage : Nat
 applicableArea : Nat
 nationwide : Nat
 deriving DecidableEq,Repr,ToJson
def priceRow (t : SafeTable) (q : Locality) :=
 (vectorAt t q).bind (fun r=>r[q.units-1]?)
def published (x : DatedMortgage × Locality) : Option PriceReport :=
 if x.2.units=0 ∨ x.2.units>4 then none else
 (chosenVersion x.1).bind fun y=>
   (priceRow (book y) x.2).map fun area=>⟨y,area,(book y).national⟩
theorem two_prices (x : DatedMortgage × Locality) (v : PriceReport) :
 published x=some v ↔ x.2.units>0 ∧ x.2.units≤4 ∧ chosenVersion x.1=some v.vintage ∧
 priceRow (book v.vintage) x.2=some v.applicableArea ∧ v.nationwide=(book v.vintage).national := by
 cases v
 cases h:chosenVersion x.1 with
 | none => simp [published,h]
 | some y =>
   cases p:priceRow (book y) x.2 <;> simp [published,h,p] <;> grind
def bay (old : Bool) : DatedMortgage × Locality :=
 (⟨⟨2025,6,15⟩,none,⟨2025,5,15⟩,old⟩,⟨"CA/SAN FRANCISCO",false,1⟩)
end TaxLaw.FinancingLaw
