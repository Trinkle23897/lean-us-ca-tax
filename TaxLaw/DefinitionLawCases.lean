import TaxLaw.InsuranceAndPayrollRules
namespace TaxLaw.DefinitionLawCases
open Lean

inductive Task where
  | alloc8853 (facts : DefinitionLaw.Benefits)
  | policyPayment (facts : DefinitionLaw.Partial)
  | textDefinition (facts : DefinitionLaw.Given)
  deriving Repr, ToJson, FromJson

inductive Answer where
  | alloc8853 (r : DefinitionLaw.Returns8853)
  | policyPayment (r : DefinitionLaw.TaxedHolder)
  | textDefinition (r : DefinitionLaw.Disposition)
  deriving Repr

instance : ToJson Answer where
  toJson
    | .alloc8853 q => toJson q
    | .policyPayment q => toJson q
    | .textDefinition q => toJson q

def run (ask : Task) : Except String Answer := do
  match ask with
  | .alloc8853 x => return .alloc8853 (← DefinitionLaw.resident8853 x)
  | .policyPayment x => return .policyPayment (← DefinitionLaw.payerTax x)
  | .textDefinition x => return .textDefinition (DefinitionLaw.consequence x)
end TaxLaw.DefinitionLawCases
