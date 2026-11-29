import TaxLaw.PublicGrants
import TaxLaw.CompanyChecks

namespace TaxLaw.Aid
open Lean

/-- Profit already reflects excluded receipts and federal deductions.
    Absence of the CA preservation clause alone does not measure
    disallowance. Enter that amount only after independent review. -/
structure Firm where
  company : Corp.Corporation2025
  grant : Grant
  deductedExpenses : Nat
  disallowedWithoutProtection : Nat
  comparisonsAndTaxYearNetTreatmentIncludingAMTConfirmed : Bool
  deriving Repr, FromJson, ToJson

def extra (x : Firm) :=
  if additional x.grant = .noAutomaticPreservation then x.disallowedWithoutProtection else 0

theorem not_tax_on_grant (x : Firm) (p : mustQualify x.grant.program = true) :
    (treatment x.grant).excluded = some x.grant.amount ∧
    (benefit x.grant = true → extra x = 0) ∧
    (benefit x.grant = false → extra x = x.disallowedWithoutProtection) := by
  have h : x.grant.program ≠ .ray103c10 := by
    intro e
    simp [mustQualify,e] at p
  simp [treatment,h,extra,additional,p]
  cases benefit x.grant <;> simp

theorem reduction_test (r : Receipts) (h : 0 < r.earlier) :
    down r = true ↔ r.later ≤ r.earlier ∧ 4*(r.earlier-r.later) ≥ r.earlier := by
  simp only [down, Bool.and_eq_true, decide_eq_true_eq]; omega

structure Result where
  excluded : Nat
  caProtection : Bool
  caAddback : Nat
  both : Corp.Both
  deriving Repr, ToJson

def adjust (x : Firm) : Except String Result := do
  let c := x.company
  let g := x.grant
  let .allHere := c.state.apportionment | throw "Review sourcing"
  let ps := [.pppCover7A,.pppSecondDraw,.venue9009a,.restaurant9009c,.eidlGrant,.targetedEIDL]
  if !covers true ps g || g.start.stamp != 20250101 || g.received.year != 2025 ||
      x.disallowedWithoutProtection > x.deductedExpenses ||
      !x.comparisonsAndTaxYearNetTreatmentIncludingAMTConfirmed then
    throw "Review 2025 grant recognition, prior cost deductions, comparisons and potential disallowance"
  let v := extra x
  let both ← Corp.calculate {c with stateAdjustmentBeforeSourcing := c.stateAdjustmentBeforeSourcing + v}
  return ⟨g.amount, additional g == .preserveOrdinaryDeductionsBasisAttributes, v, both⟩

def forgiven (comparison : Nat) : Firm :=
  let g : Grant := {
    program := .pppCover7A, evidence := true,
    start := ⟨2025,1,1⟩, received := ⟨2025,3,1⟩, amount := 25000,
    validComparisons := [⟨100000, comparison⟩]}
  ⟨Cases.company,g,25000,25000,true⟩

end TaxLaw.Aid
