import TaxLaw.GiftDisposition
import TaxLaw.TableReading
import TaxLaw.ReturnDates
namespace TaxLaw.Sections
open Lean
open Returns California
-- Distinguish §6014(a)'s express authorization, (b)'s delegation,
-- and the conditions actually published for 2025.
def extensionFields (q : ComputeRequest) (wagesFromWhichTaxWithheld : Nat)
    (reduced63c5 : Bool) :=
  (!q.onlyEmployeeDividendsOrInterest,
   decide (q.gross - wagesFromWhichTaxWithheld > 100),
   decide (q.gross ≥ 10000),q.itemized || reduced63c5)
-- §6014(b) permits these extensions. A category alone
-- does not activate one without an operative regulation.
theorem delegation_only (q : ComputeRequest) (withheld : Nat) (reduced : Bool)
    (noneGranted : q.otherAuthorizationByRegulation = false) :
    ((extensionFields q withheld reduced).2.1 ↔ q.gross > withheld + 100) ∧
    ((extensionFields q withheld reduced).2.2.1 → !mayOmitTax q) ∧
    ((extensionFields q withheld reduced).1 → !mayOmitTax q) := by
  simp [extensionFields,mayOmitTax,noneGranted];grind
theorem room_to_authorize (q : ComputeRequest)
    (authorized : q.otherAuthorizationByRegulation) :
    mayOmitTax q = q.prescribedFormAndJointRules ∧
    (¬ q.prescribedFormAndJointRules → ¬ mayOmitTax q) := by simp [mayOmitTax,authorized]

structure AskIRS where
  timelyUnextended1040orSRAndPrescribedInstructions : Bool
  directDeposit : Bool
  applyTo2026 : Bool
  onlyPub17Sources : Bool
  forms : List Nat
  deriving Repr,ToJson,FromJson

def blocksIRS := [2555,4137,4970,4972,6198,6251,8606,8615,8814,8839,8853,8889,8919]
def irs2025 (q : AskIRS) (x : TableReading.Facts) :=
  q.timelyUnextended1040orSRAndPrescribedInstructions && q.onlyPub17Sources &&
    !q.directDeposit && !q.applyTo2026 && !x.itemizes && !(TableUse.excepted false x.context) &&
    0 ≤ x.taxable && x.taxable < 100000 && !q.forms.any blocksIRS.contains

theorem compute_under_three (x : TableReading.Facts) (q : AskIRS) (approved : irs2025 q x)
    (normal : x.furtherWorksheet = false) :
    TableReading.outcome false x = .assigned "US:1" (TableReading.published false x) ∧
    ¬x.itemizes ∧ ¬q.directDeposit ∧ ∀ n ∈ blocksIRS, n ∉ q.forms := by
  simp [irs2025] at approved
  have under : TableReading.listed false x := by
    simp [TableReading.listed,TableReading.federalUse]; omega
  rw [TableReading.published_tax _ _ under]
  simp [TableReading.outcome,under,TableReading.charge,normal]; grind

theorem bill_after_notice (usual sent : Date) :
    (noticeBill usual sent).stamp = max usual.stamp (Statute.plusDays 30 sent).stamp ∧
    payBy usual true none = none ∧ payBy usual false (some sent) = some usual ∧
    payBy usual true (some sent) = some (noticeBill usual sent) := by
  refine ⟨?_,rfl,rfl,rfl⟩
  unfold noticeBill; dsimp; split <;> omega
end TaxLaw.Sections
