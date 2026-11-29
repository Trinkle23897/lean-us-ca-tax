import TaxLaw.CertifiedCare
namespace TaxLaw.DefinitionLaw
open Lean
open Conform (Daily)
inductive PaymentRule where
 | periodicIgnoresCosts | expensesMedicareSecondaryOnly | noMedicareOverlap
 | reimbursesMedicarePrimaryIncludingCoinsuranceOrDeductible
 deriving Repr,ToJson,FromJson,DecidableEq
inductive Premiums where
 | reduceFuturePremium | increaseFutureBenefits
 | onDeathOrFullSurrenderOrCancellation (maximum aggregatePremiums : Nat)
 | other
 deriving Repr,ToJson,FromJson,DecidableEq
def refundPermitted : Premiums → Bool
 | .onDeathOrFullSurrenderOrCancellation n total => n≤total
 | .other => false
 | _ => true
inductive Carrier where
 | insuranceContract
 | stateOrInstrumentality (establishedAndMaintained employeesFormerSpousesAndEnumeratedKinOnly : Bool)
 | other
 deriving Repr,DecidableEq,ToJson,FromJson
structure Covered where
 plan : Carrier
 onlyQualifiedServiceProtection : Bool
 permittedPayments : List PaymentRule
 guaranteedRenewal : Bool
 cashOrLoanRightOutsideSpecifiedRefundsAndDividends : Bool
 applicationOfDividendsAndRefundRights : List Premiums
 determinesFunctionalLossUsing : List Daily
 safeguards : Compliance
 deriving Repr,ToJson,FromJson
def filterPlan (x : Covered) :=
 let ok:=x.plan==.insuranceContract || x.plan==.stateOrInstrumentality true true
 ok && Conform.approved
   ⟨x.onlyQualifiedServiceProtection,
     x.permittedPayments.contains .reimbursesMedicarePrimaryIncludingCoinsuranceOrDeductible,
     x.guaranteedRenewal,x.cashOrLoanRightOutsideSpecifiedRefundsAndDividends,
     x.applicationOfDividendsAndRefundRights.all refundPermitted,protectedPerson x.safeguards,
     x.determinesFunctionalLossUsing⟩
def ApprovedCare (x : Covered) :=
  (x.plan=.insuranceContract ∨ x.plan=.stateOrInstrumentality true true) ∧ x.onlyQualifiedServiceProtection ∧
  .reimbursesMedicarePrimaryIncludingCoinsuranceOrDeductible∉x.permittedPayments ∧ x.guaranteedRenewal ∧
  ¬x.cashOrLoanRightOutsideSpecifiedRefundsAndDividends ∧
  (∀ r∈x.applicationOfDividendsAndRefundRights,refundPermitted r) ∧ protectedPerson x.safeguards ∧
  x.determinesFunctionalLossUsing.eraseDups.length≥5
theorem qualified_terms (x : Covered) (v : Bool) :
 some (filterPlan x)=some v ↔ (v=true ↔ ApprovedCare x) := by
 rw [Option.some.injEq,Bool.eq_iff_iff]
 simp [filterPlan,ApprovedCare,Conform.approved,and_assoc,iff_comm]

def regularCare : Covered :=
 ⟨.insuranceContract,true,[.periodicIgnoresCosts],true,false,[.increaseFutureBenefits],
   [.eating,.toileting,.transferring,.bathing,.dressing],protectedEx⟩
end TaxLaw.DefinitionLaw
