import TaxLaw.ForeignProfit
import TaxLaw.CorporateAllowances
namespace TaxLaw.Overseas
open Lean SourceReading

-- One US shareholder. Share of tested values after allocation,
-- high-tax, §952, related-dividend and oil/gas exclusions. Dollar inputs.
structure Tested where
  net : Int
  tangibleQualified : Nat
  testedInterestAfterLossAdjustments : Nat
  testedInterestIncome : Nat
  allocableForeignTax : Nat
  deriving Repr, ToJson, FromJson
structure Aggregated where
  positive : Nat
  loss : Nat
  tangible : Nat
  specifiedInterest : Nat
  allocableTax : Nat
  deriving DecidableEq, Repr, ToJson, FromJson
def aggregate (rows : List Tested) : Aggregated :=
  let pos := rows.filter (fun v => v.net > 0)
  ⟨(pos.map (·.net.toNat)).sum,(rows.map (fun x => (-x.net).toNat)).sum,
    (pos.map (·.tangibleQualified)).sum,
    (rows.map (·.testedInterestAfterLossAdjustments)).sum - (rows.map (·.testedInterestIncome)).sum,
    (pos.map (·.allocableForeignTax)).sum⟩
def exemptYield (x : Aggregated) := DRD.ratio 1 10 x.tangible - x.specifiedInterest
def netIncome (x : Aggregated) := x.positive-x.loss
def low2025 (x : Aggregated) := netIncome x - exemptYield x
def testedIncome : Article "US:951A" :=
  ⟨checked (fun q : Nat × List Tested => q.1 == 2025 || q.1 == 2026)
     (fun q => q.1 == 2025) (fun q => netIncome (aggregate q.2))
     (fun q => low2025 (aggregate q.2)) (fun (y,v) =>
       if y == 2025 then low2025 (aggregate v) else netIncome (aggregate v)) (fun _ _ => rfl)⟩
theorem tangible_removed (v : Aggregated) :
    low2025 v + min (netIncome v) (exemptYield v) = netIncome v ∧
    (v.loss ≥ v.positive → netIncome v = 0) := by
  unfold low2025 netIncome; omega

structure GrossUp where
  inclusion : Nat
  gross : Nat
  creditBeforeLimit : Nat
  deriving DecidableEq, Repr, ToJson
def deemed (old : Bool) (v : Aggregated) : GrossUp :=
  let incl := if old then low2025 v else netIncome v
  let gross := DRD.ratio incl v.positive v.allocableTax
  ⟨incl,gross,DRD.ratio (if old then 8 else 9) 10 gross⟩
def creditOnPTEP (inclusionYearEnd : California.Date) (under951A : Bool) (tax : Nat) :=
  if under951A && inclusionYearEnd.stamp > 20250628 then DRD.ratio 9 10 tax else tax
def deemedPaid : Article "US:960" :=
  ⟨direct (fun q : Nat × Aggregated × California.Date × Bool × Nat =>
      (q.1 == 2025 || q.1 == 2026) && q.2.2.1.valid)
    (fun (y,v,date,kind,paid) => (deemed (y == 2025) v, creditOnPTEP date kind paid))⟩
theorem distinct_haircuts :
    let v : Aggregated := ⟨100000,20000,300000,10000,14000⟩
    deemed true v = ⟨60000,8400,6720⟩ ∧ deemed false v = ⟨80000,11200,10080⟩ ∧
    creditOnPTEP ⟨2025,6,28⟩ true 500 = 500 ∧
    creditOnPTEP ⟨2025,6,29⟩ true 500 = 450 ∧
    creditOnPTEP ⟨2025,6,29⟩ false 500 = 500 := by decide +kernel
end TaxLaw.Overseas
