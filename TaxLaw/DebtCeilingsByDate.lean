import TaxLaw.ExpressLimitsAndPowers
import TaxLaw.HomeFinance
namespace TaxLaw.AnnualTaxLaw
open Lean
open Interest (Split usLimit caLimit residence)
deriving instance FromJson for Split

def limitsForHome (ca : Bool) (x : Split × Bool × Nat) :=
  if ca then caLimit x.2.1 x.1 x.2.2 else usLimit x.2.1 x.1

def HomeCeiling (ca : Bool) (x : Split × Bool × Nat) (v : Nat) :=
  let g := x.1.grandfather
  let old := if x.2.1 then 500000 else 1000000
  let us := if x.2.1 then 375000 else 750000
  let caEquity := if x.2.1 then 50000 else 100000
  let protectedUS := g+min x.1.legacy (old-g)
  let acquiredCA := g+min (x.1.legacy+x.1.modern) (old-g)
  if ca then
    v = acquiredCA + min caEquity (min x.1.size x.2.2 - acquiredCA)
  else v = protectedUS + min x.1.modern (us-protectedUS)

theorem equity_and_protected_balance (ca : Bool) (x : Split × Bool × Nat) (v : Nat) :
    some (limitsForHome ca x) = some v ↔ HomeCeiling ca x v := by
  cases ca <;>
   simp [limitsForHome,HomeCeiling,usLimit,caLimit,Interest.equity,Split.debts,
     Mortgage.federal,Mortgage.stateAcquisition,Mortgage.total,Mortgage.oldCap,Mortgage.newCap]
   <;> omega

def QualifiedHome : Interest.Residence → Prop
  | .principal => True
  | .second selected rented personal paid => selected ∧ (¬rented ∨ personal>14 ∧ paid<10*personal)
  | .other => False

theorem second_home_strictly_more (h : Interest.Residence) (v : Bool) :
    some (residence h) = some v ↔ (v=true ↔ QualifiedHome h) := by
  cases h <;> cases v <;> simp [QualifiedHome,residence,Interest.usedAsHome] <;> grind

/-- Calendar years starting in 2018. Input is the eligible premium
    paid and allocable to this year on qualified acquisition debt.
    P.L. 119-21 §70108(b) revives (E) only from 2026 forward. -/
structure Premium where
  contractYear : Nat
  taxYear : Nat
  separate : Bool
  agi : Int
  eligibleThisYear : Nat
  deriving Repr, ToJson, FromJson

def premiumSteps (x : Premium) :=
  let block := if x.separate then 500 else 1000
  (x.agi.toNat-100*block+block-1)/block

def insuranceAmount (ca : Bool) (x : Premium) :=
  if x.taxYear < 2018 ∨ x.contractYear > x.taxYear then none else
  if ca || x.contractYear < 2007 || (x.taxYear > 2021 && x.taxYear < 2026) then some 0
  else some ((x.eligibleThisYear*(10-premiumSteps x)+5)/10)

theorem premium_lost_for_every_fraction (x : Premium) (k : Nat) :
    premiumSteps x ≤ k ↔ x.agi.toNat ≤ (if x.separate then 500 else 1000)*(100+k) := by
  rw [←Nat.lt_succ_iff]
  cases s : x.separate <;> simp only [premiumSteps, s, Bool.false_eq_true, ↓reduceIte]
    <;> rw [Nat.div_lt_iff_lt_mul (by decide)] <;> omega

theorem expiry_and_restoration (ca : Bool) (x : Premium) (v : Nat) :
    insuranceAmount ca x=some v ↔ 2018≤x.taxYear ∧ x.contractYear≤x.taxYear ∧
      Rules.Clauses (¬ca ∧ 2007≤x.contractYear) (2022≤x.taxYear ∧ x.taxYear≤2025)
        0 ((x.eligibleThisYear*(10-premiumSteps x)+5)/10) 0 v := by
  unfold insuranceAmount Rules.Clauses
  generalize (x.eligibleThisYear*(10-premiumSteps x)+5)/10 = amt
  cases ca <;> simp <;> grind

def millionDebt : Split × Bool × Nat := (⟨0,0,1000000,0⟩,false,1600000)
def annualInsurance (year : Nat) : Premium := ⟨2019,year,false,100001,2500⟩
end TaxLaw.AnnualTaxLaw
