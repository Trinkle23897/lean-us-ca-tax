import California.CorpusRules
import California.Equity
import California.Local
import California.Administration
import California.Sales
import California.Property

namespace California.Statute
open Lean TaxCode.Individual

/-- Proofs include the source keys. If an edition changes or a sentence
    moves, these boundary examples require a new review. -/
theorem stock_addback (h : Household) (a : Adjustments) (agi ss : Int) (gain : Nat) :
    clause848.version = "RTC18152.201892197" ∧
    clause848.rule.apply? true (.incorporation "1202") = some (.irc false) ∧
    stateAGI h {a with excluded1202Gain := a.excluded1202Gain + gain} agi ss =
      stateAGI h a agi ss + gain := by
  refine ⟨rfl, by rfl, ?_⟩
  unfold stateAGI; dsimp; omega

theorem use_tax_amendment :
    clause2463.version = "RTC6406.20262318" ∧
    clause2463.rule.apply? true (.when .calendar ⟨2026,12,31⟩) = some (.condition false) ∧
    clause2463.rule.apply? true (.when .calendar ⟨2027,1,1⟩) = some (.condition true) :=
  ⟨rfl, rfl, rfl⟩

/-- Parametric equivalence between a literal year window and the
    corresponding guard used in the separate future-year calculation. -/
theorem settlement_window (y : Nat) (hy : 1 ≤ y) :
    clause1074.version = "RTC22000.20262329" ∧
    clause1074.rule.apply? true (.when .taxableBegin ⟨y,1,1⟩) =
      some (.condition (decide (2026 ≤ y ∧ y < 2030))) := by
  refine ⟨rfl, ?_⟩
  simp [clause1074, Reading.apply?, Period.test, Date.valid, Date.stamp,
        show y > 0 from hy]
  grind

theorem fee_petition (n : Nat) (oral : Bool) (h : n ≤ 30) :
    clause2231.version = "RTC55083.19924071" ∧
    clause2231.rule.apply? true (.process (.petition n oral)) =
      some (.reconsider oral (if oral then 10 else 0)) ∧
    Admin.petition n true true oral = (true, oral) := by
  simp [clause2231, Reading.apply?, Procedure.evaluate, Admin.petition, h]

/-- These two provisions use the same cutoff, even though the seller must
    calculate the qualifying sales for each provision separately. -/
theorem nexus_threshold (previous current : Nat) :
    clause3561.version = "RTC6203.2019345" ∧
    clause3639.version = "RTC7262.20193410" ∧
    clause3561.rule.apply? true (.amount current) = clause3639.rule.apply? true (.amount current) ∧
    (Sales.economicNexusCents previous current = true ↔
      clause3561.rule.apply? true (.amount previous) = some (.condition true) ∨
      clause3561.rule.apply? true (.amount current) = some (.condition true)) := by
  refine ⟨rfl, rfl, rfl, ?_⟩
  change decide (previous > 50000000 ∨ current > 50000000) = true ↔
    some (Answer.condition (decide ((previous : Int) > 50000000))) = some (.condition true) ∨
    some (Answer.condition (decide ((current : Int) > 50000000))) = some (.condition true)
  simp
  omega

theorem corporate_nol_test (income : Int) (ordinary : Nat) :
    clause3165.version = "RTC24416.24.20244213" ∧
    Enterprise.allowedNOL income ordinary =
      if clause3165.rule.apply? true (.amount (100 * income)) = some (.condition true)
      then ordinary else 0 := by
  refine ⟨rfl, ?_⟩
  change (if income < 1000000 then ordinary else 0) =
    if some (Answer.condition (decide (100 * income < 100000000))) = some (.condition true)
    then ordinary else 0
  have h : (100 * income < 100000000) ↔ income < 1000000 := by omega
  simp [h]

theorem deed_threshold (price lien : Nat) :
    clause2714.version = "RTC11911.19671332" ∧
    (Property.deedTaxCents price lien > 0 ↔
      clause2714.rule.apply? true (.amount (Int.ofNat (price-lien))) = some (.condition true)) := by
  refine ⟨rfl, ?_⟩
  change Property.deedTaxCents price lien > 0 ↔
    some (Answer.condition (decide (Int.ofNat (price-lien) > 10000))) = some (.condition true)
  simp [Property.deedTaxCents]
  split <;> omega

/-- Section 19041(a), calendar count before consideration of any extensions. -/
theorem nominal_protest_date :
    clause2925.version = "RTC19041.199993111" ∧
    clause2925.rule.apply? true (.deadline ⟨2025,1,16⟩) =
      some (.nominalDeadline ⟨2025,3,17⟩) := by decide +kernel

/-- ID, version and block must agree. A missing rule, unknown context or
    insufficient evidence is never an instruction to impose zero tax. -/
structure Inquiry where
  id : Nat
  version : String
  block : Nat
  contextVerified : Bool
  question : Question
  deriving FromJson, ToJson

def inquire (i : Inquiry) : Except String Json := do
  let some c := clauses[i.id]? | throw "Unknown rule number"
  if c.version != i.version || c.block != i.block then throw "Edition or block mismatch"
  return Json.mkObj [
    ("version", toJson c.version), ("block", toJson c.block), ("text", toJson c.rule.render),
    ("rule", toJson c.rule), ("finding", toJson (c.rule.apply? i.contextVerified i.question))]

end California.Statute
