import TaxLaw.CheckCaliforniaLevyExemptions

namespace TaxLaw.CheckCalifornia
open Lean StatutoryCheck

/- Section 41172.5(a)(2) prints 41127.5. The installment authority is
   41127.6. Decide the case only where both readings have the same effect.
   Unlike section 7094.1, section 41172.5 does not exclude jeopardy. -/
def surchargeLevy (x : LevyFindings) : LevyFindings :=
  { x with agencyFoundJeopardy := false }

def disputedAgreement : String :=
  "RTC 41172.5(a)(2) and (b) cite an agreement under 41127.5. Resolve its relation to 41127.6."

def emergencyReturnRun (x : LevyFindings) : Outcome Restitution :=
  let read := fun a => propertyReturnRun .emergencyPhone a (some "41174") (surchargeLevy x)
  if read "41127.5" = read "41127.6" then read "41127.5" else .needs disputedAgreement

def emergencyReturnLaw (x : LevyFindings) (y : Outcome Restitution) : Prop :=
  let cited := propertyReturnLaw .emergencyPhone "41127.5" (some "41174") (surchargeLevy x)
  let enabling := propertyReturnLaw .emergencyPhone "41127.6" (some "41174") (surchargeLevy x)
  (cited y ∧ enabling y) ∨ (y = .needs disputedAgreement ∧ ¬∃ z, cited z ∧ enabling z)

theorem emergencyReturn_agrees (x : LevyFindings) (y : Outcome Restitution) :
    emergencyReturnRun x = y ↔ emergencyReturnLaw x y := by
  simp only [emergencyReturnRun, emergencyReturnLaw, ← propertyReturn_agrees]
  split <;> grind

def phoneRestitution : Rule := rule emergencyReturnLaw emergencyReturnRun emergencyReturn_agrees
  {levyForInstallment .emergencyPhone "41127.6" with agencyFoundLevyContraryToLaw := true}

theorem agreement_reference_matters :
    let x := levyForInstallment .emergencyPhone "41127.6"
    emergencyReturnRun x = .needs disputedAgreement ∧
    emergencyReturnRun {x with agreementsAllowingThisLevy := ["A"]} = .outside ∧
    emergencyReturnRun {x with agencyFoundJeopardy := true, agencyFoundLevyContraryToLaw := true} =
      .ordinary ⟨false,32000,some "41174"⟩ := by decide +kernel

end TaxLaw.CheckCalifornia
