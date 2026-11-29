import TaxLaw.InterestShift
import TaxLaw.TableReading
namespace TaxLaw.OrdinaryBase
open Lean
open Lists TableUse TableReading
def estateTrust (x : Context) := x.kind == .estate || x.kind == .trust
theorem federal_bar (x : Context) :
    Lists.read (.logic .barsAny) [7,8]
      (evidenceFor [(7,x.kind == .periodChange),(8,estateTrust x)]) =
      if excepted false x then .resolved (.test .exceptionApplies) else .review := by
  evaluate_group
  cases k : x.kind <;> simp [excepted,estateTrust,k]
theorem state_bar (x : Context) :
    Lists.read (.logic .barsAny) [2,3,4]
      (evidenceFor [(2,x.specialDistribution),(3,x.kind == .periodChange),(4,estateTrust x)]) =
      if excepted true x then .resolved (.test .exceptionApplies) else .review := by
  evaluate_group
  cases k : x.kind <;> cases d : x.specialDistribution <;> simp [excepted,estateTrust,k,d]

theorem taxable_then_table (ca : Bool) (x : TableReading.Facts)
    (row : listed ca x) (permit : excepted ca x.context = false)
    (regular : x.furtherWorksheet = false) :
    outcome ca x = .assigned (if ca then "CA:17041" else "US:1") (published ca x) ∧
    (ca = false → x.taxable < 100000) ∧ (ca = true → x.taxable ≤ 100000) := by
  rw [published_tax ca x row]
  simp [outcome,row,permit,regular,charge]
  cases ca <;> simp [listed,federalUse] at * <;> omega
open Definitions
theorem artist_tests (x : Artist)
    (filing : !x.married7703a || x.apartAllYear || x.joint6013) :
    Lists.read (.logic .allOf) [36,37,38]
       (evidenceFor [(36,(x.artsPayAggregatedByDistinctEmployer.filter (· ≥ 200)).length ≥ 2),
                     (37,10*x.expenses162>x.grossFromAllArtsEmployment),
                     (38,x.jointAGIWithoutThisCategory≤16000)]) =
       .resolved (.test (.condition (performing x))) := by
  evaluate_group; simp [performing,filing,Bool.and_assoc]
theorem reimbursement_fails (x : Reimbursement)
    (applies : x.connectionToEmployeeServicesPartVI && x.arrangementWithEmployer) :
    Lists.read (.logic .anyOf) [47,48] (evidenceFor
       [(47,!(x.requiresSubstantiation || x.regulations274dWaiveForPortion)),
        (48,x.rightToKeepExcess)]) =
       .resolved (.test (.condition (!accountable x))) := by
  evaluate_group; simp [accountable,applies]
-- The statutory increase before rounding and before the 
-- post-2017 override. Amounts here are in 1/10000 dollars.
theorem former_increase (indexBP y : Nat) (useYear : 1989 < y) :
    Lists.read (.quantity .product) [10,11] (Lists.pair 10 11 2000 indexBP) =
       .resolved (.amount ⟨(unrounded1988 y indexBP : Int)-20000000,1⟩) := by
  simp [unrounded1988,useYear,Lists.read,select,amount,Lists.pair,Values.positions,Lists.Operator.arityOk]
  omega
end TaxLaw.OrdinaryBase
