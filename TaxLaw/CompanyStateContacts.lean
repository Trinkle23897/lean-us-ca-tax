import TaxLaw.IssuerClosingAndCredits

namespace TaxLaw.CorporateEarningsLaw
open Lean (ToJson)
open EnterpriseLaw
open ReturnsAndCollectionLaw (Resolution resolve permits prescribed_effect)

structure PeriodTaxes where
  nexus : FactorOrder
  protectedTrade : Bool
  minimumFranchise : Nat
  chapter2Regular : Nat
  chapter3AfterOffset : Nat
  stateCredits : Nat
  stateAMT : Nat
  federalRegular : Nat
  taxes : CompanyTaxes
  deriving Repr, DecidableEq, ToJson

-- Show the two California chapters before credits and AMT.
-- The deductible amount is taken from the actual joint return.
def splitChapters (r : CompanyResult) : PeriodTaxes :=
  let c := r.tax.california
  let first := if r.attributed.doingUnder23101 then c.regular.toNat else c.minimum.toNat
  let second := if r.attributed.doingUnder23101 then 0 else (sourceForFirm r).chapter3AfterOffset
  ⟨r.attributed,r.tax.protectedTrade,c.minimum.toNat,first,second,c.credits.toNat,c.amt.toNat,
   r.tax.federal.regular,companyTaxLines r.tax⟩
theorem no_duplicate_state_measure (f : Firm) (r : CompanyResult) (h : corporation f = .ok r) :
    (splitChapters r).chapter2Regular + (splitChapters r).chapter3AfterOffset = r.tax.california.regular.toNat := by
  by_cases a : r.attributed.doingUnder23101
  · simp [splitChapters,a]
  · have e := (from_income_only f r ((company_iff _ _).mp h) a).2
    simp only [sourceQuestion] at e
    simp only [splitChapters,ite_eq_right a]
    omega
abbrev JointTaxableIssuer := Firm
def issuerWithState (x : Firm) := (corporation x).toOption.map splitChapters
def issuerWithStateRule (k : String) (x : Firm) : Option (Resolution PeriodTaxes) :=
  if ["US:11","23101","23113","23114","23151","23151.1","23153","23181",
      "23183","23183.1","23186","23501","23503"].contains k then
    (issuerWithState x).map fun a => .onlyWhen true a a else none
theorem issuerWithState_cases (k : String) (q : Firm) (v : PeriodTaxes) :
    resolve (issuerWithStateRule k) q = some v ↔ permits (issuerWithStateRule k) q v :=
  prescribed_effect _ _ _

def onlyRegistered : Firm :=
  let x := outsider 0
  let a := {x.company.state.activities with qualifiedHere := true}
  let c := {x.company with nonbusinessHere := 20000,state := {x.company.state with activities := a}}
  {x with registration := .continuing,company := c}
def taxByIndustry (leasing : Bool) := stable ⟨.financing,leasing⟩
theorem registration_with_source :
    (issuerWithState onlyRegistered).map (fun v =>
      (v.chapter2Regular,v.chapter3AfterOffset,v.taxes.californiaTax,v.taxes.stateDeductionOnFederal))
      = some (800,968,1768,1768) := by decide +kernel
theorem leasing_affects_both_taxes :
    (issuerWithState (taxByIndustry true)).map (fun v => (v.taxes.californiaTax,v.federalRegular)) =
      some (8840,19144) ∧
    (issuerWithState (taxByIndustry false)).map (fun v => (v.taxes.californiaTax,v.federalRegular)) =
      some (10840,18724) := by decide +kernel
end TaxLaw.CorporateEarningsLaw
