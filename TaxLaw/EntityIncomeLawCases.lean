import TaxLaw.EntityReadingTable
namespace TaxLaw.EntityIncomeLawCases
open Lean

inductive Task where
  | exemptGroups (facts : EntityIncomeLaw.Filing)
  | commonProperty (facts : EntityIncomeLaw.HOA)
  | officeHolder (facts : EntityIncomeLaw.PoliticalYear)
  | inLieu (facts : EntityIncomeLaw.PairedFunds)
  | twoReturns (facts : EntityIncomeLaw.Shareholder)
  | textEntityIncome (facts : EntityIncomeLaw.Given)
  deriving Repr, ToJson, FromJson

inductive Answer where
  | exemptGroups (r : EntityIncomeLaw.TaxOnActivity)
  | commonProperty (r : TaxExempt.SpecialTax)
  | officeHolder (r : TaxExempt.SpecialTax)
  | inLieu (r : EntityIncomeLaw.FundLiability)
  | twoReturns (r : EntityIncomeLaw.TwoReturns)
  | textEntityIncome (r : EntityIncomeLaw.Disposition)
  deriving Repr

instance : ToJson Answer where
  toJson
    | .exemptGroups q => toJson q
    | .commonProperty q => toJson q
    | .officeHolder q => toJson q
    | .inLieu q => toJson q
    | .twoReturns q => toJson q
    | .textEntityIncome q => toJson q

def run (ask : Task) : Except String Answer := do
  match ask with
  | .exemptGroups x => return .exemptGroups (← EntityIncomeLaw.onBothForms x)
  | .commonProperty x => return .commonProperty (← EntityIncomeLaw.homeownerBill x)
  | .officeHolder x => return .officeHolder (← EntityIncomeLaw.fundReturn x)
  | .inLieu x => return .inLieu (← EntityIncomeLaw.bothFunds x)
  | .twoReturns x => return .twoReturns (← EntityIncomeLaw.companyAndHolder x)
  | .textEntityIncome x => return .textEntityIncome (EntityIncomeLaw.consequence x)
end TaxLaw.EntityIncomeLawCases
