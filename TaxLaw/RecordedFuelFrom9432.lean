import TaxLaw.SingleRuleBinding
import TaxLaw.InterstateFuels
import TaxLaw.RegionalFuel

namespace TaxLaw.SingleDecisionsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

inductive RecordedFuelFrom9432Question where
  | reserveCA9432 («amount» : Nat) («distribution» : Nat) («refunds» : Nat) («specialLicenseFees» : Nat)
  | administrationCA9433 («fee» : Nat) («appropriated» : Nat)
  | valleyCA9502_5 («losAngeles» : Bool) («valleyPopulation» : Nat) («countyPopulation» : Nat) («total» : Nat) («spentInValley» : Nat)
  | countyTransfersCA9505 («gross» : Nat) («cost» : Nat) («toCounty» : Nat) («toCities» : Nat) («agreement» : Bool)
  | ordinanceCA9506 («mirrorsParts2_3_31» : Bool) («substitutesCounty» : Bool)
  deriving Repr, ToJson, FromJson

def recordedFuelFrom9432Plan : RecordedFuelFrom9432Question → Plan Finding
  | .reserveCA9432 a0 a1 a2 a3 =>
    let d : SourceReading.Decision Nat := FuelSale.reserve_9432.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2,a3))
    ⟨"9432",[[computed d]]⟩
  | .administrationCA9433 a0 a1 =>
    let d : SourceReading.Decision Nat := FuelSale.administration_9433.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"9433",[[computed d]]⟩
  | .valleyCA9502_5 a0 a1 a2 a3 a4 =>
    let d : SourceReading.Decision Bool := FuelSale.valley_9502_5.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2,a3,a4))
    ⟨"9502.5",[[implication d a0 ((a2>0 && a4*a2≥a3*a1)) rfl]]⟩
  | .countyTransfersCA9505 a0 a1 a2 a3 a4 =>
    let d : SourceReading.Decision (Nat × Bool) := FuelSale.countyTransfers_9505.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2,a3,a4))
    ⟨"9505",[[computed d]]⟩
  | .ordinanceCA9506 a0 a1 =>
    let d : SourceReading.Decision Bool := FuelSale.ordinance_9506.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"9506",[[predicate d]]⟩

def recordedFuelFrom9432Rule := readPlan recordedFuelFrom9432Plan
theorem recordedFuelFrom9432_cases (k : String) (x : RecordedFuelFrom9432Question) (v : Judgments Finding) :
    resolve (recordedFuelFrom9432Rule k) x = some v ↔ permits (recordedFuelFrom9432Rule k) x v :=
  prescribed_effect _ _ _
end TaxLaw.SingleDecisionsLaw
