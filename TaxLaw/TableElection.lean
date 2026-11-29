import TaxLaw.StateTitles
import TaxLaw.TableReading
namespace TaxLaw.Assess
open Lean
open TableReading
open TaxCode.Individual (Filing)
deriving instance Repr,FromJson,ToJson for TableReading.Facts
deriving instance ToJson for TableReading.Result

def StatutoryBar (ca : Bool) (p : TableUse.Context) :=
  p.kind = .estate ∨ p.kind = .trust ∨ p.kind = .periodChange ∨ (ca ∧ p.specialDistribution)
def AnnualUse (ca : Bool) (q : TableReading.Facts) :=
   if ca then 1 ≤ q.taxable ∧ q.taxable ≤ 100000 else 0 ≤ q.taxable ∧ q.taxable < 100000
theorem bar_types (ca : Bool) (p : TableUse.Context) : TableUse.excepted ca p ↔ StatutoryBar ca p := by
  cases k : p.kind <;> simp [StatutoryBar,TableUse.excepted,k]
theorem secretary (ceiling : Filing → Int) (coversItemizers : Bool) (q : Facts) :
   federalUse ceiling coversItemizers q ↔ ceiling q.filing ≥ 20000 ∧
     (coversItemizers ∨ ¬q.itemizes) ∧ 0 ≤ q.taxable ∧ q.taxable ≤ ceiling q.filing := by
   simp [federalUse];grind
theorem annual_limits (ca : Bool) (q : Facts) : listed ca q ↔ AnnualUse ca q := by
   cases ca <;> simp [AnnualUse,listed,federalUse];omega

-- Statutory exceptions take precedence even when there is no table row.
def tableOrder (ca : Bool) (q : Facts) : Result :=
   if TableUse.excepted ca q.context then .barred else outcome ca q
def TaxTableRule (ca : Bool) (q : Facts) : Result → Prop
  | .barred => StatutoryBar ca q.context
  | .noPublishedRow => ¬StatutoryBar ca q.context ∧ ¬AnnualUse ca q
  | .worksheet => ¬StatutoryBar ca q.context ∧ AnnualUse ca q ∧ q.furtherWorksheet
  | .assigned asTax amount =>
     ¬StatutoryBar ca q.context ∧ AnnualUse ca q ∧ ¬q.furtherWorksheet ∧
     asTax = (if ca then "CA:17041" else "US:1") ∧ amount = published ca q
theorem assigned_row (ca : Bool) (q : Facts) (r : Result) :
   some (tableOrder ca q) = some r ↔ TaxTableRule ca q r := by
   have h := published_tax ca q
   cases r <;> simp only [TaxTableRule,←annual_limits,←bar_types,tableOrder,outcome,charge,Option.some.injEq] <;> grind
theorem two_ceilings (q : Facts) (x : q.taxable = 100000)
    (a : q.furtherWorksheet = false) (b : TableUse.excepted true q.context = false) :
    tableOrder false q = .noPublishedRow ∧ tableOrder true q = .assigned "CA:17041" (published true q) := by
  have no : TableUse.excepted false q.context = false := by
    have f := TableUse.excludes_both q.context
    grind
  obtain ⟨us,ca,_⟩ := cutoff q x
  simp [tableOrder,outcome,us,ca,b,no,a,charge,published_tax _ _ ca]
end TaxLaw.Assess
