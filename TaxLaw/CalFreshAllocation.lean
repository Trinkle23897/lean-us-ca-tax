import TaxLaw.TaxableRemainder
namespace TaxLaw.SaleExemptionsLaw
open Lean
open California
/-! §6373. Federal facts describe actual statutory benefits and
any effective repeal of the federal participation restriction. -/
structure Basket where
 date : Date
 federalRepealEffective : Option Date
 grossBeforeTax : Nat
 otherwiseTaxable : Nat
 qualifyingBenefits : Nat
 deriving Repr,ToJson,FromJson

def completeBasket (x : Basket) :=
 x.date.valid && x.federalRepealEffective.all (·.valid) &&
 x.otherwiseTaxable≤x.grossBeforeTax && x.qualifyingBenefits≤x.grossBeforeTax

def federalChange (x : Basket) := x.federalRepealEffective.any
 (fun d => d.stamp/100 < x.date.stamp/100)

structure Allocation where
 exemptUnder6373 : Nat
 statutoryBenefitsAppliedToTaxable : Nat
 taxableCash : Nat
 otherExemptCash : Nat
 deriving Repr,DecidableEq,ToJson

def firstDollar (x : Basket) :=
 let exempt := min x.qualifyingBenefits x.otherwiseTaxable
 let base := Products.remaining x.otherwiseTaxable x.qualifyingBenefits
 Allocation.mk x.qualifyingBenefits exempt base (x.grossBeforeTax-x.qualifyingBenefits-base)

def foodStamps (x : Basket) :=
 if completeBasket x && !federalChange x then some (firstDollar x) else none

theorem benefits_first (x : Basket) (v : Allocation) :
 foodStamps x=some v ↔ completeBasket x ∧ ¬federalChange x ∧
 v.exemptUnder6373=x.qualifyingBenefits ∧
 v.statutoryBenefitsAppliedToTaxable=min x.otherwiseTaxable x.qualifyingBenefits ∧
 v.statutoryBenefitsAppliedToTaxable+v.taxableCash=x.otherwiseTaxable ∧
 v.otherExemptCash+v.taxableCash+v.exemptUnder6373=x.grossBeforeTax := by
 cases v
 simp [foodStamps,firstDollar,completeBasket,Products.remaining];grind

theorem no_reimbursement_on_benefits (x : Basket) (v : Allocation)
   (h : foodStamps x=some v) (all : x.otherwiseTaxable≤x.qualifyingBenefits) (rate : Nat) :
   Sales.gross v.taxableCash 0 rate=0 := by
 have := (benefits_first x v).mp h
 have e : v.taxableCash=0 := by omega
 simp [e,Sales.gross]

def alternativeDeduction (r : Bool × Nat × Nat) :=
 if r.1 && 100*r.2.2≥2*r.2.1 then some r.2.2 else none

theorem minimum_alternative (r : Bool × Nat × Nat) (a : Nat) :
 alternativeDeduction r=some a ↔ r.1 ∧ a=r.2.2 ∧ a ≥ (r.2.1+49)/50 := by
 simp [alternativeDeduction];grind

def groceries (redeemed : Nat) : Basket := ⟨⟨2025,6,14⟩,none,10000,6000,redeemed⟩
end TaxLaw.SaleExemptionsLaw
