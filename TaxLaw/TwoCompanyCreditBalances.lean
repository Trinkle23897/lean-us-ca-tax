import TaxLaw.CreditExceptionsUnderBEAT
namespace TaxLaw.MinimumLaw
open Lean
open Minimum (Year Credit)
open Alt (Accounts AnnualAccount)

structure CompanyYears where
  statements : Accounts
  federalPrior : List Year
  californiaPrior : List Year
  completeHistoryNoOwnershipChangesAndOtherCreditLimitsChecked : Bool
  singleTaxpayerBEATBaseAmountsAlreadyClassifiedAndSupported : Bool
  deriving Repr, ToJson, FromJson

/-- The only other federal credit is the FTC. The California
    business credits in this route must precede §23453. -/
def companyHistory (p : CompanyYears) :=
  let c := p.statements.company
  let s := c.state
  p.completeHistoryNoOwnershipChangesAndOtherCreditLimitsChecked &&
  p.singleTaxpayerBEATBaseAmountsAlreadyClassifiedAndSupported &&
  c.us.retained.isNone && s.priorMinimumCredit == 0 && s.businessBelowTMT == 0 &&
  s.lowIncomeHousingCredit == 0 && s.unusedSpecialCreditAgainstAMT == 0 &&
  [p.federalPrior,p.californiaPrior].all (fun ys =>
    ys.all (fun y => y.began < 2025) && decide (ys.map Year.began).Nodup)

def stateBalance (p : CompanyYears) :=
  (Minimum.balance .californiaCompany 2025 p.californiaPrior).toNat

def stateFirst (x : CompanyYears) : Accounts :=
  let s := x.statements
  let c := s.company
  let state := {c.state with priorMinimumCredit := stateBalance x}
  {s with company := {c with state}}

def prioritizedCA (p : CompanyYears) (a : AnnualAccount) :=
  let c := a.company.california
  min (c.regular - max c.minimum c.tmt).toNat
      (min 5000000 p.statements.company.state.businessAboveTMT)

def taxableCompany (p : CompanyYears) (a : AnnualAccount) (ca : Bool) : PriorYears :=
  if ca then
    let c := a.company.california
    let other := prioritizedCA p a
    ⟨⟨true,p.californiaPrior,[⟨other,"",false,false⟩],c.regular.toNat,0,c.tmt.toNat⟩,
     companyHistory p,(c.regular - c.minimum - other).toNat⟩
  else
    let u := a.company.federal
    ⟨⟨true,p.federalPrior,[⟨u.foreignCredit,"B",false,false⟩],u.regular,u.beat,u.tentative⟩,
     companyHistory p,u.netTax⟩

structure CompanyAfter where
  afterCACreditBeforeUSCredit : AnnualAccount
  federalCredit : Credit
  californiaCredit : Credit
  federalNet : Nat
  combinedNet : Int
  deriving Repr, ToJson

def payBoth (a : AnnualAccount) (us ca : Credit) : CompanyAfter :=
  let owed := a.company.federal.netTax - us.allowed
  ⟨a,us,ca,owed,a.company.california.tax + owed⟩

/-- Schedule P (100) constrains the state credit separately by
    TMT and the minimum franchise tax. The latter can bind even
    when TMT is zero. -/
def applyCompanyCredits (p : CompanyYears) (a : AnnualAccount) : Option CompanyAfter := do
  let ca ← availablePrior (some true) (taxableCompany p a true)
  let us ← availablePrior none (taxableCompany p a false)
  if a.company.california.credits = prioritizedCA p a + ca.allowed ∧
     us.allowed + a.company.federal.tentative ≤ a.company.federal.netTax
  then some (payBoth a us ca) else none

def AfterPrior (p : CompanyYears) (a : AnnualAccount) (z : CompanyAfter) :=
  availablePrior (some true) (taxableCompany p a true) = some z.californiaCredit ∧
  availablePrior none (taxableCompany p a false) = some z.federalCredit ∧
  a.company.california.credits = prioritizedCA p a + z.californiaCredit.allowed ∧
  z.afterCACreditBeforeUSCredit = a ∧
  z.federalNet + z.federalCredit.allowed = a.company.federal.netTax ∧
  a.company.federal.tentative ≤ z.federalNet ∧
  z.combinedNet = a.company.california.tax + z.federalNet

theorem posted_separately (p : CompanyYears) (a : AnnualAccount) (z : CompanyAfter) :
    applyCompanyCredits p a = some z ↔ AfterPrior p a z := by
  cases z
  unfold applyCompanyCredits AfterPrior
  simp only [Bind.bind, Option.bind_eq_some_iff, payBoth]
  grind

def currentLiability (above : Nat) : CompanyYears :=
  let s := Alt.pages 45000000 5000000
  let company := {s.company with
      operatingProfit := 600000000, stateDeduction := .currentLiabilityDeductible,
      state := {s.company.state with businessAboveTMT := above}}
  let statement := {s.statement with net := 800000000}
  ⟨{s with company,statement},[⟨2024,45000000,0,0⟩],[⟨2024,18000000,0,0⟩],true,true⟩
end TaxLaw.MinimumLaw
