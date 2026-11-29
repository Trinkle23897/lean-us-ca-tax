import TaxLaw.SaltTiming
namespace TaxLaw.OptionalSales
open Lean
/-- Exempt classes and lower-rate classes in §164(b)(5)(C). -/
def exceptions : Item → Bool
  | .food | .clothing | .medicalSupplies | .vehicle _ => true
  | _ => false

structure Deviation where
  kind : Item
  applicableRate : Option Nat

-- The residual broad range and single rate involve factual and
-- legal judgments. Return only deviations that may be weighed.
def remains (generalRate : Nat) (x : Deviation) :=
  match x.applicableRate with
  | none => !exceptions x.kind
  | some rate => rate != generalRate &&
      !(exceptions x.kind && rate < generalRate) &&
      !(match x.kind with | .vehicle _ => true | _ => false)

theorem exempt_and_reduced (r rate : Nat) (x : Item)
    (special : exceptions x) (less : rate < r) :
    remains r ⟨x,none⟩ = false ∧ remains r ⟨x,some rate⟩ = false := by
  simp [remains,special,less]

def consideredPaid (separate notBusiness : Bool) (amountStated paidSeller : Nat) :=
  if separate && notBusiness then min amountStated paidSeller else 0

theorem stated_part (a b : Bool) (amt paid : Nat) :
    consideredPaid a b amt paid ≤ amt ∧ consideredPaid a b amt paid ≤ paid ∧
    (0 < consideredPaid a b amt paid ↔ a ∧ b ∧ 0 < amt ∧ 0 < paid) := by
  cases a <;> cases b <;> simp [consideredPaid]; omega

theorem reimbursing_or_compensating (x : Charge) (complements : Bool) :
    eligible {x with nature := .useOrStorageOrConsumption complements} ↔
    x.paid.valid2025 ∧ x.stateLocalTaxPaidByConsumer ∧ x.onBuyerOrSeparatelyStated ∧
    ¬x.business ∧ complements := by simp [eligible,broad]; grind

-- Duties of the Secretary in preparing the tables, not tests to be
-- reapplied by a household using an official table. §68(b) was
-- amended. Do not silently turn the cross-reference into a number.
structure Design where
  reflectsParagraph : Bool
  otherItemsOnly : Bool
  averageConsumptionByState : Bool
  status : Bool
  dependents : Bool
  agi : Bool
  rates : Bool

def requiredDesign (d : Design) :=
  d.reflectsParagraph && d.otherItemsOnly && d.averageConsumptionByState &&
  d.status && d.dependents && d.agi && d.rates

def requiredCoverage (operative68 : Option Int) (agi : Int) :=
  operative68.map fun ceiling => decide (agi ≤ ceiling)

theorem coverage_is_minimum (d : Design) (agi ceiling : Int) (high : ceiling < agi) :
    (requiredDesign d ↔ d.reflectsParagraph ∧ d.otherItemsOnly ∧ d.averageConsumptionByState ∧
      d.status ∧ d.dependents ∧ d.agi ∧ d.rates) ∧
    requiredCoverage (some ceiling) agi = some false ∧ requiredCoverage none agi = none ∧
    band agi.toNat < 19 := by
  simp [requiredDesign,requiredCoverage,band_valid]; grind
end TaxLaw.OptionalSales
