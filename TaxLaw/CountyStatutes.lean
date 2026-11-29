import TaxLaw.CountyRemittance
import TaxLaw.PenaltyWindow
import TaxLaw.StateIncome
namespace TaxLaw.CountyCharge
open Lean
open SourceReading

-- A positive statement about this specific article's output.
-- Omission, a negative applicability finding and an amount
-- of zero are three different cases.
theorem assessed_full (basis : Option Bool) (subject : Bool) (full : Nat) :
    Parcel.fullValue.rule.run ⟨basis,(subject,full)⟩ = Decision.effect full ↔
    basis = some true ∧ subject := (requires_basis _ _ _).1

theorem no_city_income (p : Taxable.LocalLevy) :
    Rules.Clauses
      (p.byEnumeratedLocalBody ∧ p.imposedCollectedOrCausedOnAnyPersonalIncome)
      p.otherwiseAuthorizedBusinessLicenseMeasuredByGrossReceipts
      false true false (Taxable.prohibits p) := by
  simp only [Rules.Clauses,Taxable.prohibits]; grind

theorem lien_on_land (lien collected : Bool) (n : Nat) (odd : Bool) :
    BillPayment.otherLiens.rule.run ⟨some true,(lien,collected,n,odd)⟩ =
      Decision.effect (if lien ∧ collected then some (California.Property.installments n 0 odd true)
                       else none) := by
  cases lien <;> cases collected <;> rfl

theorem supervisor_election (localCounty timely replaced : Bool) :
    BillPayment.splitElection.rule.run ⟨some true,(localCounty,timely,replaced)⟩ =
      Decision.effect true ↔ localCounty ∧ timely ∧ replaced = false := by
  change Decision.effect (localCounty && timely && !replaced) = Decision.effect true ↔ _
  simp [and_assoc]

theorem ordinary_roll (b : BillPayment.SecuredBill) :
    let q := Subject.mk (some true) b
    let sums := BillPayment.splitBill b
    (BillPayment.november.rule.run q = Decision.effect (Secured.dueDate false,sums.1) ↔
      b.localResolutionSplitsPersonal = false) ∧
    (BillPayment.bothFebruary.rule.run q = Decision.effect (Secured.dueDate true,sums.2) ↔
      b.localResolutionSplitsPersonal) := by
  change (applyWhen _ (!b.localResolutionSplitsPersonal) _ = _ ↔ _) ∧
    (applyWhen _ b.localResolutionSplitsPersonal _ = _ ↔ _)
  rw [(requires_basis _ _ _).1,(requires_basis _ _ _).1]
  simp

theorem payment_priority (second paid alreadyDefaulted priorDelinquent : Bool) :
    let x := Subject.mk (some true) (second,paid,alreadyDefaulted,priorDelinquent)
    let ok := alreadyDefaulted = false ∧ (second = false ∨ paid)
    (BillPayment.prior.rule.run x = Decision.effect true ↔ ok) ∧
      (BillPayment.sequential.rule.run x = Decision.effect true ↔ ok) := by
  change (Decision.effect (BillPayment.canPaySeparate _ _ _) = Decision.effect true ↔ _) ∧
         (Decision.effect (BillPayment.canPaySeparate _ _ _) = Decision.effect true ↔ _)
  simp [BillPayment.canPaySeparate]
end TaxLaw.CountyCharge
