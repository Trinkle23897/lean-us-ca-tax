import TaxLaw.CreditQueries
namespace TaxLaw.FilingCreditCases
open Lean

inductive Task where
  | familyElection (facts : Personal.Input)
  | compareBands (facts : FilingCredit.Band)
  | documentRoles (facts : FilingCredit.PersonQuery)
  | recertification (facts : FilingCredit.Disallowance)
  | earnedCategories (facts : FilingCredit.EarnedInputs)
  | creditTerritories (facts : FilingCredit.Calculation)
  | advanceComparison (facts : FilingCredit.Advance)
  | benefitExclusion (facts : FilingCredit.CreditRefund)
  | stateYouthCases (facts : FilingCredit.CAReview)
  | creditAdministration (facts : FilingCredit.StateTask)
  | bothFamilyCredits (facts : FilingCredit.Worksheet)
  deriving Repr, ToJson, FromJson

inductive Answer where
  | familyElection (r : Personal.Output)
  | compareBands (r : FilingCredit.PrintedPair)
  | documentRoles (r : FilingCredit.Roles)
  | recertification (r : FilingCredit.Action)
  | earnedCategories (r : FilingCredit.Amounts)
  | creditTerritories (r : FilingCredit.ChildLines)
  | advanceComparison (r : FilingCredit.Reconciliation)
  | benefitExclusion (r : FilingCredit.Disposition)
  | stateYouthCases (r : California.Refundables)
  | creditAdministration (r : FilingCredit.StateAnswer)
  | bothFamilyCredits (r : FilingCredit.FederalCredits)
  deriving Repr

instance : ToJson Answer where
  toJson
    | .familyElection q => toJson q
    | .compareBands q => toJson q
    | .documentRoles q => toJson q
    | .recertification q => toJson q
    | .earnedCategories q => toJson q
    | .creditTerritories q => toJson q
    | .advanceComparison q => toJson q
    | .benefitExclusion q => toJson q
    | .stateYouthCases q => toJson q
    | .creditAdministration q => toJson q
    | .bothFamilyCredits q => toJson q

def run (ask : Task) : Except String Answer := do
  match ask with
  | .familyElection x => return .familyElection (← FilingCredit.householdTax x)
  | .compareBands x => return .compareBands (← FilingCredit.showBand x)
  | .documentRoles x => return .documentRoles (← FilingCredit.classify x)
  | .recertification x => return .recertification (FilingCredit.recertify x)
  | .earnedCategories x => return .earnedCategories (← FilingCredit.amounts x)
  | .creditTerritories x => return .creditTerritories (← FilingCredit.childTax x)
  | .advanceComparison x => return .advanceComparison (FilingCredit.reconcile x)
  | .benefitExclusion x => return .benefitExclusion (← FilingCredit.disposition x)
  | .stateYouthCases x => return .stateYouthCases (← FilingCredit.reviewedCA x)
  | .creditAdministration x => return .creditAdministration (FilingCredit.stateDuties x)
  | .bothFamilyCredits x => return .bothFamilyCredits (← FilingCredit.evaluateCredits x)
end TaxLaw.FilingCreditCases
