import TaxLaw.EscapeAmount
namespace TaxLaw.RealLaw
open Lean
-- IRC §164(d)(2)(B), RTC §24346(b)(4). Exact fractions
-- use the day count as the common denominator. The relevant election
-- is federal §461(c) or California §24681(b), respectively.
structure NeverAllowed where
  property : SALT.Transfer
  accrualMethod : Bool
  electionToAccrueRatably : Bool
  otherwiseUndeductibleNumerator : Nat
  deriving Repr,ToJson,FromJson
def canAccelerate (x : NeverAllowed) := x.accrualMethod && !x.electionToAccrueRatably
def onSaleDate (x : NeverAllowed) : Option (Nat × Nat) :=
  if !uniformYear x.property || x.otherwiseUndeductibleNumerator > SALT.numerator x.property then none
  else some (SALT.deemedAccrual (SALT.numerator x.property) x.accrualMethod x.electionToAccrueRatably
             x.otherwiseUndeductibleNumerator,SALT.days x.property)
theorem deemed_accrual (x : NeverAllowed) (v : Nat × Nat) :
    onSaleDate x = some v ↔ uniformYear x.property ∧ v.2 = SALT.days x.property ∧
    x.otherwiseUndeductibleNumerator ≤ SALT.numerator x.property ∧
    (canAccelerate x → v.1 = x.otherwiseUndeductibleNumerator) ∧ (¬canAccelerate x → v.1 = 0) := by
  cases v
  unfold onSaleDate SALT.deemedAccrual canAccelerate
  split <;> simp_all <;> grind
def accrueExample (ratable : Bool) : NeverAllowed := ⟨irsClosing true,true,ratable,36500⟩

-- Full recognition is residual. Unresolved or known special cases
-- need the separate provision, never an inferred zero.
structure Recognition where
  realizedGainOrLoss : Int
  specialRecognitionProvision : Option Bool
  deriving Repr,ToJson,FromJson
def ordinaryGain (x : Recognition) :=
  if x.specialRecognitionProvision == some false then some x.realizedGainOrLoss else none
theorem residual_rule (x : Recognition) (n : Int) :
    ordinaryGain x = some n ↔ x.specialRecognitionProvision = some false ∧ n = x.realizedGainOrLoss := by
  simp [ordinaryGain];grind
end TaxLaw.RealLaw
