import TaxLaw.CorporateReturn
namespace TaxLaw.CorpContactCases
open Lean

inductive Task where
  | companyContacts (facts : CorpContact.Filing)
  deriving Repr, ToJson, FromJson

inductive Answer where
  | companyContacts (r : CorpContact.Result)
  deriving Repr

instance : ToJson Answer where
  toJson
    | .companyContacts q => toJson q

def run (ask : Task) : Except String Answer := do
  match ask with
  | .companyContacts x => return .companyContacts (← CorpContact.file x)
end TaxLaw.CorpContactCases
