import TaxLaw.PriorSheet
import TaxLaw.PriorPrinted
import TaxLaw.TableReading
import TaxLaw.BodyLanguage
import TaxLaw.IncomeClaims
namespace TaxLaw.Assess
open Lean
open TaxCode.Individual (Filing)
theorem printed24 (f : Filing) : bands24 f = posted24 f := by cases f <;> decide +kernel
theorem both_tax_tables (u s : Filing) (x y : Nat)
    (urow : x < 100000) (srow : 1 ≤ y ∧ y ≤ 100000) :
    (Printed.entry u x irs24.lines).map Int.toNat = some (ordinary24 false u x) ∧
    (Printed.entry s y ftb24.lines).map Int.toNat = some (ordinary24 true s y) := by
  rw [all_dollars irs24 u x (by omega) (by omega), all_dollars ftb24 s y (by omega) (by omega)]
  simp [ordinary24,urow]
-- The same dollar can be in the FTB table and outside the IRS table.
theorem two_cutoffs (f : Filing) :
    (Printed.entry f 100000 ftb24.lines).map Int.toNat = some (ordinary24 true f 100000) ∧
    ordinary24 false f 100000 = (Elections.historicalCents .base24 f 100000+50)/100 := by
  exact ⟨(both_tax_tables f f 0 100000 (by decide) (by decide)).2,rfl⟩
end TaxLaw.Assess
