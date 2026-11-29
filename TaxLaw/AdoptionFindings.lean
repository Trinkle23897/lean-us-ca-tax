import TaxLaw.NormApplication
import TaxLaw.AdoptionReturn
import TaxLaw.EnumeratedBase
namespace TaxLaw.Norms
open Lean
open PersonalCredit
def ageAgency : Norms.Rule :=
  ⟨.inCase,"an adoption of a child with special needs which becomes final during a taxable year",.plain,"the taxpayer",.shallLaw,"be treated as having paid during such year qualified adoption expenses with respect to such adoption in an amount equal to the excess (if any) of $10,000 over the aggregate qualified adoption expenses actually paid or incurred by the taxpayer with respect to such adoption during such taxable year and all prior taxable years"⟩
def helped : Norms.Rule :=
  ⟨.inCase,"an adoption of a child with special needs which becomes final during a taxable year",.plain,"the qualified adoption expenses with respect to such adoption for such year",.shallLaw,"be increased by an amount equal to the excess (if any) of $10,000 over the actual aggregate qualified adoption expenses with respect to such adoption during such taxable year and all prior taxable years"⟩
def needID : Norms.Rule :=
  ⟨.unlessTail,"the taxpayer includes (if known) the name, age, and TIN of such child on the return of tax for the taxable year",.noCapital,"credit",.shallLaw,"be allowed under this section with respect to any eligible child"⟩
def noSecond : Norms.Rule :=
  ⟨.plain,"",.noCapital,"credit",.shallLaw,"be allowed under subsection (a) for any expense for which a deduction or credit is allowed under any other provision of this chapter"⟩
def noGrant : Norms.Rule :=
  ⟨.plain,"",.noCapital,"credit",.shallLaw,"be allowed under subsection (a) for any expense to the extent that funds for such expense are received under any Federal, State, or local program"⟩
def earlierFirst : Norms.Rule :=
  ⟨.purposes,"the preceding sentence",.plain,"credits",.shallLaw,"be treated as used on a first-in first-out basis"⟩
def localMax : Norms.Rule :=
  ⟨.plain,"",.plain,"The credit",.shallNotLaw,"exceed two thousand five hundred dollars ($2,500) per minor child"⟩

def eligibleChild23 (ageAtExpense : Nat) (incapableOfSelfCare : Bool) :=
  ageAtExpense < 18 || incapableOfSelfCare
theorem adopted_age (n : Nat) (unable : Bool) :
    Lists.read (.logic .anyOf) [22,23] (OrdinaryBase.evidenceFor [(22,n<18),(23,unable)]) =
      .resolved (.test (.condition (eligibleChild23 n unable))) := by evaluate_group; rfl

-- Both determinations must be made by the same competent
-- government. Use the date-appropriate §23(d) for an
-- incorporation by reference, as well as for the credit.
structure Finding where
  agency : Agency
  cannotOrShouldNotReturnHome : Bool
  specificFactorPreventsPlacementWithoutAssistance : Bool
  citizenOrResident : Bool
  deriving Repr,ToJson,FromJson
def agencyAccepted (tribe : Bool) (a : Agency) :=
  a == .state || (tribe && a == .indianTribe)
def assistanceNeeded (x : Finding) (tribe : Bool) :=
  agencyAccepted tribe x.agency && x.cannotOrShouldNotReturnHome &&
    x.specificFactorPreventsPlacementWithoutAssistance && x.citizenOrResident
theorem government_findings (x : Finding) :
    Lists.read (.logic .allOf) [25,26,27] (OrdinaryBase.evidenceFor
      [(25,agencyAccepted true x.agency && x.cannotOrShouldNotReturnHome),
       (26,x.specificFactorPreventsPlacementWithoutAssistance),(27,x.citizenOrResident)]) =
      .resolved (.test (.condition (assistanceNeeded x true))) := by
  evaluate_group; simp [assistanceNeeded,Bool.and_assoc]
theorem two_governments (x : Finding) (tribal : x.agency = .indianTribe) :
    (assistanceNeeded x true ↔ x.cannotOrShouldNotReturnHome ∧
      x.specificFactorPreventsPlacementWithoutAssistance ∧ x.citizenOrResident) ∧
    !assistanceNeeded x false := by simp [assistanceNeeded,agencyAccepted,tribal,and_assoc]

theorem special_expense (x : Adoption)
    (status : x.jointOrEligibleSeparateAndIdentification) (other : !x.spousesChild) :
    Quoted.interpret (.directive ageAgency) (some true) (conveyed (some (specialNeeds x)) none) =
         yesEntry .affirm (specialNeeds x) ∧
    (specialNeeds x → qualifiedExpense x = 17280-x.usedExpensesPreviousYears) := by
  refine ⟨sufficient_effect ageAgency .inCase _ _ (by check_words) rfl (by decide) rfl rfl rfl,?_⟩
  simp [qualifiedExpense,status]; grind
theorem no_double_adoption (x : Adoption) (c : Cost) :
    Quoted.interpret (.directive noSecond) (some true) (conveyed none none) = yesEntry .deny true ∧
    Quoted.interpret (.directive noGrant) (some true) (conveyed none none) = yesEntry .deny true ∧
    (c.otherFederalCreditOrDeduction → eligibleSpend x c = 0) ∧
    (c.reimbursedOrFunded ≤ c.amount → eligibleSpend x c + c.reimbursedOrFunded ≤ c.amount) := by
  refine ⟨legal_finding noSecond (by check_words) rfl rfl _ rfl,legal_finding noGrant (by check_words) rfl rfl _ rfl,?_⟩
  simp only [eligibleSpend,atOwnCost]; grind
end TaxLaw.Norms
