import TaxLaw.PriorMinimumOnBothReturns
namespace TaxLaw.MinimumLaw
open Lean
def MinimumAcrossCompanies (p : CompanyYears) (v : CompanyAfter) :=
  let a := v.afterCACreditBeforeUSCredit
  CompanyReturn p v ∧
  Gives .more59 (.applicable (p.statements.company.us.group,false)) (.applicable a.company.federal.camtApplicable) ∧
  Gives .incomeBooks (.statement (.liability,p.statements.statement)) (.statement a.book) ∧
  Gives .more59 (.foreign (companyForeign p a)) (.foreign a.credit) ∧
  Gives .computed55 (.charge (assessedUS p a)) (.charge (expectedUS a)) ∧
  Gives .noCompanyBooks (.exclude (.corporateCA,.afsi56A)) (.exclude true) ∧
  Gives .companyState (.stateAmount (assessedState p a)) (.stateAmount (expectedState a)) ∧
  Gives .credit53 (.carry (taxableCompany p a false)) (.carry v.federalCredit) ∧
  Gives .creditCompany (.carry (taxableCompany p a true)) (.carry v.californiaCredit) ∧
  a.company.caTaxDeductibleFederally = Corp.deduct p.statements.company.stateDeduction a.company.california.tax ∧
  v.combinedNet = a.company.california.tax + v.federalNet ∧
  ∃ b : Alt.ErosionResult,
    b.tax = a.company.federal.beat ∧
    Gives .beat (.bill (withPriorCredit (paymentTotals p a) v.federalCredit.allowed)) (.bill b) ∧
    Gives .beforeBEAT (.bill (withPriorCredit (paymentTotals p a) v.federalCredit.allowed)) (.bill b)

theorem state_liability_before_federal_credit (p : CompanyYears) (v : CompanyAfter) :
    companyWithCredits p = .ok v ↔ MinimumAcrossCompanies p v := by
  rw [calculated_from_history]
  constructor
  · intro ledger
    have checks := ledger.2.2.1
    simp only [companyBooksAgree,stateDeducted,Bool.and_eq_true,beq_iff_eq,and_assoc] at checks
    obtain ⟨book,applicable,foreign,us,ca,bill,paid⟩ := checks
    obtain ⟨b,assessed,agrees⟩ := Option.map_eq_some_iff.mp bill
    rw [← no_circular_credit _ v.federalCredit.allowed] at assessed
    have result := liftRule .bill assessed
    obtain ⟨stateCredit,federalCredit,_,_,_,_,total⟩ := ledger.2.2.2
    exact ⟨ledger, (entered ..).mpr (liftRule .applicable applicable),
           (entered ..).mpr (liftRule .statement book), (entered ..).mpr (liftRule .foreign foreign),
           (entered ..).mpr (liftRule .charge us), rfl, (entered ..).mpr (liftRule .stateAmount ca),
           (entered ..).mpr (liftRule .carry federalCredit), (entered ..).mpr (liftRule .carry stateCredit),
           paid,total,b,agrees,(entered ..).mpr result,(entered ..).mpr result⟩
  · exact fun h => h.1
end TaxLaw.MinimumLaw
