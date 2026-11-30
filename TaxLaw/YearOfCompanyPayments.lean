import TaxLaw.StateInstallmentQuestions
import TaxLaw.FederalInstallmentQuestions

namespace TaxLaw.CorporateEarningsLaw

def upFrontYear (f : JointTaxableIssuer) (us ca : Nat) : IssuerCashYear :=
  let start := fun n => DepositHistory.mk noPastEstimate true [⟨1,⟨2025,4,15⟩,100*n⟩] {}
  ⟨f,start us,start ca,{},none,none,false,true⟩
def sourcePayments := upFrontYear onlyRegistered 23149 1768
def financialPayments : IssuerCashYear :=
  let q := upFrontYear (EnterpriseLaw.stable ⟨.bank,false⟩) 18724 5420
  {q with california := {q.california with past := businessHistory 5420 50000}
          stateFinancialPrior := some ⟨true,50000,800⟩}
def ordinarySeasonalYear : IssuerCashYear :=
  let x := upFrontYear (taxByIndustry true) 19144 1768
  {x with california := (seasonalCAQuarter 0).year.account}
def minimumCompanyPayments : IssuerCashYear :=
  let f := taxByIndustry true
  let firm := {f with company := {f.company with operatingProfit := 0}}
  {upFrontYear firm 0 799 with stateRelief := {onlyMinimumAndSubsDue19025Established := true}}
def projectedControlQuarter (owner : Nat) : FederalPeriod :=
  let x := newFederalEstimate 19000
  let elected := {realizedDuring false 7 with
    elected951ForYear := [foreignEstimates owner]
    electedCreditsFullyAllowable := true}
  let h := {x.account with methods := {annual := some elected}}
  ⟨{x with account := h},.first,true,none⟩
def alternateMinimumCash : IssuerCashYear :=
  let f := EnterpriseLaw.stable ⟨.operating,false⟩
  let a := {Cases.largeCo.state.activities with qualifiedHere := false}
  let co := {Cases.largeCo with state := {Cases.largeCo.state with activities := a}}
  let x := upFrontYear {f with company := co,ledger23101 := [EnterpriseLaw.own a]} 50000000 17680000
  {x with federal := {x.federal with past := businessHistory 21000000 100000000}
          california := {x.california with past := businessHistory 8840000 100000000}}

set_option maxRecDepth 100000 in
theorem corporate_waiver_preserves_annual_tax :
    (companyDeposits alternateMinimumCash).map (fun c =>
      (c.us.corporateAMTExcluded,c.us.taxAfterRelief,c.us.payments.estimatedPenaltyCents,
       c.federalBalance.balanceBeforeEstimatedPenalty,c.stateBalance.balanceBeforeEstimatedPenalty)) =
       some (100000000,50000000,0,10000000000,0) := by decide +kernel
set_option maxRecDepth 100000 in
theorem annual_balance_is_separate :
    (companyDeposits financialPayments).map (fun c =>
      (c.ca.payments.estimatedPenaltyCents,c.stateBalance.balanceBeforeEstimatedPenalty)) = some (0,542000) ∧
    (companyDeposits sourcePayments).map (·.federalBalance.balanceBeforeEstimatedPenalty) = some 0 ∧
    (companyDeposits minimumCompanyPayments).map (·.stateBalance.balanceBeforeEstimatedPenalty) = some 100 := by
  decide +kernel
theorem no_disguised_duplicate_payment :
    let x := financialPayments
    companyDeposits {x with california := {x.california with payments := x.california.payments ++
      [⟨1,⟨2025,6,16⟩,80000⟩]}} = none := by decide +kernel
end TaxLaw.CorporateEarningsLaw
