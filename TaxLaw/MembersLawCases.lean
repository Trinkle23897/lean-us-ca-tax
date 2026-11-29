import TaxLaw.OneElectionTwoReturns
namespace TaxLaw.MembersLawCases
open Lean

inductive Task where
  | twoActiveMembers (facts : MembersLaw.TwoMembers)
  | textMembers (facts : MembersLaw.Given)
  deriving Repr, ToJson, FromJson

inductive Answer where
  | twoActiveMembers (r : MembersLaw.FamilyOfReturns)
  | textMembers (r : MembersLaw.Disposition)
  deriving Repr

instance : ToJson Answer where
  toJson
    | .twoActiveMembers q => toJson q
    | .textMembers q => toJson q

def run (ask : Task) : Except String Answer := do
  match ask with
  | .twoActiveMembers x => return .twoActiveMembers (← MembersLaw.together x)
  | .textMembers x => return .textMembers (MembersLaw.consequence x)
end TaxLaw.MembersLawCases
