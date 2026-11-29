import TaxLaw.ObligationsOfRetirementTrusts
namespace TaxLaw.FiduciaryLaw
open Lean
open TaxExempt (PlanKind Transaction Related Action)

/-- Relative means a family member under §267(c)(4) of the
    individual trust creator or substantial contributor. Both
    corporate percentages include indirect ownership. -/
def Counterparty : Related → Prop
  | .unrelated => False
  | .controlled votes value => 5000 ≤ votes ∨ 5000 ≤ value
  | .creatorOfTrust | .substantialContributor | .specifiedFamily => True

def Disallowed (p : PlanKind) : Action → Prop
  | .lend interest secured debt employer =>
     ¬interest ∨ (¬secured ∧
       (p≠.neither → ∀ n, debt=some n → ¬DeemedSecurity n) ∧
       (TaxExempt.qualified401 p → ∀ t, employer=some t → ¬EmployerException t))
  | .pay paid reasonable | .substantialPurchase paid reasonable => paid>reasonable
  | .substantialSale received adequate => received<adequate
  | .preferentialService => True
  | .diversion substantial => substantial

theorem who_and_what (t : Transaction) :
    TaxExempt.barred t ↔ Counterparty t.party ∧ Disallowed t.qualifyingEntity t.event := by
  have u : TaxExempt.related t.party ↔ Counterparty t.party := by
    cases t.party <;> simp [TaxExempt.related,Counterparty]
  have debtOK (n : TaxExempt.Note) : TaxExempt.deemedSecurity n ↔ DeemedSecurity n :=
    (issue_and_assets n _).mp rfl
  have employerOK (a : TaxExempt.Approval) : TaxExempt.employerException a ↔ EmployerException a :=
    by simpa [employerSafe] using (loans_at_interest (true,a) _).mp rfl
  have test (p : PlanKind) (x : Action) : TaxExempt.suspect p x ↔ Disallowed p x := by
    cases x <;> simp [TaxExempt.suspect,TaxExempt.suspectWith,Disallowed,←debtOK,←employerOK]
    rename_i i z debt emp
    cases debt <;> cases emp <;> simp <;> grind
  simp [TaxExempt.barred,u,test]

def kinds503 (ca : Bool) (t : PlanKind) :=
  if ca then TaxExempt.qualified401 t else TaxExempt.federallyTested t

theorem plans_tested (ca : Bool) (t : PlanKind) (v : Bool) :
    some (kinds503 ca t)=some v ↔
      (v ↔ t=.qualified401 true ∨ (ca ∧ t=.qualified401 false) ∨
             (¬ca ∧ t=.exempt501c17or18)) := by
  cases t <;> cases ca <;> cases v <;>
    simp [kinds503,TaxExempt.qualified401,TaxExempt.federallyTested]

def prohibited503 (ca : Bool) (t : Transaction) :=
   kinds503 ca t.qualifyingEntity && TaxExempt.barred t

theorem tested_transaction (ca : Bool) (t : Transaction) (v : Bool) :
    some (prohibited503 ca t)=some v ↔
     (v ↔ kinds503 ca t.qualifyingEntity ∧ Counterparty t.party ∧
       Disallowed t.qualifyingEntity t.event) := by
   cases v <;> simp [prohibited503,←who_and_what]
end TaxLaw.FiduciaryLaw
