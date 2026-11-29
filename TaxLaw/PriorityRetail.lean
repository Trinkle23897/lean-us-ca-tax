import TaxLaw.PriorityParent
import TaxLaw.FoodClaim
namespace TaxLaw.Priority
open Lean
open Quoted

open Dine
-- Reconcile §6359(f) with §6359(d)(1)..(7). The election
-- addresses the sixth ground only. A meal, taxable hot sale,
-- admission or other independently excluding ground still wins.
theorem limited_override (p : Dine.Counter) (separated : separate p.sale)
    (covered : suitable p.sale.serving) (positive : p.tests = some true) :
    interpret storeFood (some true) (given storeFoodAt .conflictOnPoint true) =
      found .currentControlsOnConflict ∧
    sixth p.sale p.tests = some false ∧
    sixth {p.sale with election := .electedFailedRecords} p.tests = some true ∧
    ((claim p).exempt6359 = some true ↔
      p.sale.humanConsumption ∧ foodProduct p.sale.item = some true ∧
      ¬specified p.sale ∧ ¬admission p.sale.door ∧ ¬p.sale.vending ∧
        ¬missingEvidence p.sale p.tests) := by
  refine ⟨choose storeFoodAt .despite true "paragraph (6) of subdivision (d)" true (by decide),?_,?_,?_⟩
  · simp [sixth,separated]
  · simp [sixth,separate,covered,positive]
  · rw [substantiation,exempt_conditions]
    simp [separated,specified]; grind

theorem records_failure (p : Dine.Counter)
    (failed : p.sale.election = .electedFailedRecords)
    (covered : suitable p.sale.serving) (positive : p.tests = some true) :
    (claim p).revoked ∧ (claim p).exempt6359 = some false ∧
    exemptAtSale (claim p) none = none := by
  have h : denial p.sale p.tests = some true := by simp [denial,sixth,separate,covered,failed,positive]
  have c : claim p = special p := by rw [loss_of_exemption p]; simp [Dine.exception,h]
  rw [c]
  simp [special,failed,exemptAtSale,Lists.combine]
end TaxLaw.Priority
