import TaxLaw.DebtAndRiskLedger
namespace TaxLaw.BarrierLaw
open Lean
-- 267(c) constructive ownership applies to 707(b) **excluding**
-- the rule for partners in (c)(3). Compare the exact fractions.
-- For two partnerships use the same persons on both sides.
open California.Enterprise (Factor)
structure Interests where
 capital : Factor
 profits : Factor
 deriving Repr,FromJson,ToJson
def properPart (x : Factor) := x.total>0 && x.here≤x.total
def validPart (p : Interests) := properPart p.capital && properPart p.profits
def overEach (risk : Bool) (p : Interests) :=
 let k:=if risk then 10 else 2
 k*p.capital.here>p.capital.total || k*p.profits.here>p.profits.total
structure Dealer where
 ownedInFirst : Interests
 secondCommonOwners : Option Interests
 attributed267cWithoutPartnerRule : Bool
 deriving Repr,FromJson,ToJson
def relatedPair (risk : Bool) (p : Dealer) :=
 if p.attributed267cWithoutPartnerRule && validPart p.ownedInFirst &&
    p.secondCommonOwners.all validPart then
   some (overEach risk p.ownedInFirst && p.secondCommonOwners.all (overEach risk))
 else none
def majorityAt (points : Nat) (p : Interests) :=
 100*p.capital.here>points*p.capital.total ∨ 100*p.profits.here>points*p.profits.total
def RequiredOwners (risk : Bool) (p : Dealer) (v : Bool) :=
 let cut:=if risk then 10 else 50
 p.attributed267cWithoutPartnerRule ∧ validPart p.ownedInFirst ∧
 (∀ s∈p.secondCommonOwners,validPart s) ∧
 (v=true ↔ majorityAt cut p.ownedInFirst ∧ ∀ s∈p.secondCommonOwners,majorityAt cut s)
theorem ownership_at_both (risk : Bool) (p : Dealer) (v : Bool) :
 relatedPair risk p=some v ↔ RequiredOwners risk p v := by
 have h (s : Interests) :
     overEach risk s = true ↔ majorityAt (if risk then 10 else 50) s := by
   cases risk <;>simp [overEach,majorityAt] <;>omega
 simp only [relatedPair,RequiredOwners,←h]
 cases p.secondCommonOwners <;>cases v <;> simp <;>grind
structure InternalSale where
 ownership : Dealer
 partnershipInterestSold : Bool
 capitalInHandsOfBuyer : Bool
 gainOrLoss : Int
 deriving Repr,FromJson,ToJson
structure Character where
 deniedAndSubjectTo267d : Nat
 gainTreatedAsOrdinary : Nat
 relatedPartnerships267a2 : Bool
 deriving Repr,DecidableEq,ToJson
def transferred (p : InternalSale) :=
 (relatedPair false p.ownership).map fun r =>
  Character.mk (if r && !p.partnershipInterestSold then (-p.gainOrLoss).toNat else 0)
    (if r && !p.capitalInHandsOfBuyer then p.gainOrLoss.toNat else 0)
    (r && p.ownership.secondCommonOwners.isSome)
theorem transfer_by_partner (x : InternalSale) (c : Character) :
 transferred x=some c ↔ ∃ r,RequiredOwners false x.ownership r ∧
   c.deniedAndSubjectTo267d=(if r ∧ ¬x.partnershipInterestSold then (-x.gainOrLoss).toNat else 0) ∧
   c.gainTreatedAsOrdinary=(if r ∧ ¬x.capitalInHandsOfBuyer then x.gainOrLoss.toNat else 0) ∧
   (c.relatedPartnerships267a2 ↔ r ∧ x.ownership.secondCommonOwners.isSome) := by
 cases c
 simp [transferred,Option.map_eq_some_iff,ownership_at_both]
 grind
def holding (n : Nat) : Dealer := ⟨⟨⟨n,10000⟩,⟨0,10000⟩⟩,none,true⟩
def soldInside (n : Nat) (gain : Int) : InternalSale := ⟨holding n,false,false,gain⟩
end TaxLaw.BarrierLaw
