import TaxLaw.DistributionReturn

namespace TaxLaw.CorporateEarningsLaw
open Lean

structure CompanyTaxes where
  californiaBeforeLoss : Int
  federalBeforeLoss : Int
  stateDeductionOnFederal : Nat
  californiaTax : Int
  federalTax : Nat
  totalTax : Int
  deriving DecidableEq, Repr, ToJson
def companyTaxLines (c : Corp.Both) : CompanyTaxes :=
  ⟨c.caBeforeLoss,c.federal.beforeLoss,c.caTaxDeductibleFederally,c.california.tax,c.federal.netTax,c.netTax⟩
structure InvestorTaxes where
  californiaAGI : Int
  federalAGI : Int
  californiaTax : Int
  federalTax : Int
  totalTax : Int
  deriving DecidableEq, Repr, ToJson
def investorTaxLines (i : Personal.Output) : InvestorTaxes :=
  ⟨i.california.worldAGI,i.federal.line.agi,i.california.netTax,i.federal.line.netTax,i.netTax⟩
end TaxLaw.CorporateEarningsLaw
