import TaxLaw.ArticlesInTheSale
namespace TaxLaw.PropertyPartnerLawCases
open Lean

inductive Task where
  | partnerSale (facts : PropertyPartnerLaw.Selling)
  | textPropertyPartner (facts : PropertyPartnerLaw.Given)
  deriving Repr, ToJson, FromJson

inductive Answer where
  | partnerSale (r : PropertyPartnerLaw.TwoSales)
  | textPropertyPartner (r : PropertyPartnerLaw.Disposition)
  deriving Repr

instance : ToJson Answer where
  toJson
    | .partnerSale q => toJson q
    | .textPropertyPartner q => toJson q

def run (ask : Task) : Except String Answer := do
  match ask with
  | .partnerSale x => return .partnerSale (← PropertyPartnerLaw.sell x)
  | .textPropertyPartner x => return .textPropertyPartner (PropertyPartnerLaw.consequence x)
end TaxLaw.PropertyPartnerLawCases
