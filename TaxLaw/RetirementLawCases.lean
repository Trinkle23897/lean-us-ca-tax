import TaxLaw.BothRetirementReturns
namespace TaxLaw.RetirementLawCases
open Lean

inductive Task where
  | deferredWages (facts : RetirementLaw.Return409)
  | pensionElection (facts : RetirementLaw.BeneficiaryReturn)
  | charityMinimum (facts : RetirementLaw.IRACharityReturn)
  | sponsorBooks (facts : RetirementLaw.SponsorReturn)
  | textRetirement (facts : RetirementLaw.Given)
  deriving Repr, ToJson, FromJson

inductive Answer where
  | deferredWages (r : Remuneration.Result)
  | pensionElection (r : RetirementLaw.RecipientTax)
  | charityMinimum (r : RetirementLaw.QCDReturn)
  | sponsorBooks (r : RetirementLaw.SponsorResult)
  | textRetirement (r : RetirementLaw.Disposition)
  deriving Repr

instance : ToJson Answer where
  toJson
    | .deferredWages q => toJson q
    | .pensionElection q => toJson q
    | .charityMinimum q => toJson q
    | .sponsorBooks q => toJson q
    | .textRetirement q => toJson q

def run (ask : Task) : Except String Answer := do
  match ask with
  | .deferredWages x => return .deferredWages (← RetirementLaw.deferredReturn x)
  | .pensionElection x => return .pensionElection (← RetirementLaw.wageAndPension x)
  | .charityMinimum x => return .charityMinimum (← RetirementLaw.charityDue x)
  | .sponsorBooks x => return .sponsorBooks (← RetirementLaw.sponsorBooks x)
  | .textRetirement x => return .textRetirement (RetirementLaw.consequence x)
end TaxLaw.RetirementLawCases
