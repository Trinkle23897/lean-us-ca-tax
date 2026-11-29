import TaxLaw.TwoCompanyCreditBalances
namespace TaxLaw.MinimumLaw
open Lean
open Alt (AnnualAccount Assessment CATentative ErosionCase)

def assessedUS (x : CompanyYears) (a : AnnualAccount) : Assessment :=
  let u := a.company.federal
  ⟨.corporation x.statements.company.us.group false a.book.beforeLoss
     (Alt.fsloss x.statements.statement.fsLosses) u.beat, u.regular,0,u.foreignCredit,a.credit.total⟩
def expectedUS (a : AnnualAccount) : BaseAmounts :=
  let u := a.company.federal
  ⟨u.tentative, u.regular-u.foreignCredit + (if u.camtApplicable then u.beat else 0), u.addedCAMT⟩

def assessedState (x : CompanyYears) (a : AnnualAccount) : CATentative :=
  let c := a.company.california
  let kind := if x.statements.company.state.bankOrFinancial then Alt.CATax.financial
              else if a.company.classification = .incomeOnly then .incomeOnly else .franchise
  ⟨kind,c.taxable.toNat,c.amti,c.regular.toNat,0⟩
def expectedState (a : AnnualAccount) : BaseAmounts :=
  let s := a.company.california
  ⟨s.tmt.toNat, s.regular.toNat, s.amt.toNat⟩

/-- The aggregates must be verified as disjoint, with the same
    taxpayer in the percentage and modified income calculations. -/
def paymentTotals (p : CompanyYears) (a : AnnualAccount) : ErosionCase :=
  let x := p.statements.company.us
  let e := x.erosion
  let u := a.company.federal
  ⟨true, Corp.largeReceipts x.group,e.bankDealerClass,
    [⟨.ordinaryDeduction,true,true,e.benefits,0⟩],e.denominator-e.benefits,
    u.beforeLoss-u.loss.old-u.loss.recent+e.nolBenefit,u.regular,u.foreignCredit,0,0,
    p.singleTaxpayerBEATBaseAmountsAlreadyClassifiedAndSupported⟩

def companyForeign (p : CompanyYears) (a : AnnualAccount) : AMTForeign :=
  (p.statements.statement.electFTC && a.company.federal.camtApplicable,
   a.book.cfcNow,p.statements.foreignTax)

def stateDeducted (p : CompanyYears) (a : AnnualAccount) :=
  a.company.caTaxDeductibleFederally == Corp.deduct p.statements.company.stateDeduction a.company.california.tax

def companyBooksAgree (p : CompanyYears) (a : AnnualAccount) :=
  statedAFSI (.liability,p.statements.statement) == some a.book &&
  subjectOrExcluded (p.statements.company.us.group,false) == some a.company.federal.camtApplicable &&
  current59 (companyForeign p a) == some a.credit &&
  allOf55 (assessedUS p a) == some (expectedUS a) &&
  stateCompany (assessedState p a) == some (expectedState a) &&
  (beat2025 (withPriorCredit (paymentTotals p a) 0)).map Alt.ErosionResult.tax == some a.company.federal.beat &&
  stateDeducted p a

def finishCompany (p : CompanyYears) (a : AnnualAccount) :=
  if companyBooksAgree p a then applyCompanyCredits p a else none

def companyWithCredits (p : CompanyYears) : Except String CompanyAfter := do
  if !companyHistory p then
    throw "Verify complete corporate returns, ownership and eligible credit classes. Use each prior year once."
  let a ← Alt.byStatement (stateFirst p)
  match finishCompany p a with
  | none => .error "Compare the federal and California tax bases, payment categories and prior credit amounts."
  | some r => .ok r

def CompanyReturn (p : CompanyYears) (v : CompanyAfter) :=
  let a := v.afterCACreditBeforeUSCredit
  companyHistory p ∧ Alt.byStatement (stateFirst p) = .ok a ∧ companyBooksAgree p a ∧ AfterPrior p a v

theorem calculated_from_history (p : CompanyYears) (v : CompanyAfter) :
    companyWithCredits p = .ok v ↔ CompanyReturn p v := by
  have same (a : AnnualAccount) (h : applyCompanyCredits p a = some v) :
      v.afterCACreditBeforeUSCredit = a := ((posted_separately p a v).mp h).2.2.2.1
  simp only [CompanyReturn,←posted_separately]
  cases hist : companyHistory p <;> simp [companyWithCredits,hist]
  · intro h
    cases h
  cases r : Alt.byStatement (stateFirst p) <;> simp only [Bind.bind,Except.bind]
  · simp
  rename_i a
  cases f : finishCompany p a <;> simp [finishCompany] at f ⊢ <;> grind

def highPayments : CompanyYears :=
  let p := currentLiability 5000000
  let x := p.statements.company
  let e := {x.us.erosion with benefits := 800000000}
  {p with statements := {p.statements with company := {x with us := {x.us with erosion := e}}}}
end TaxLaw.MinimumLaw
