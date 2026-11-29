import TaxLaw.OldRemission
namespace TaxLaw.TraderRights
open SourceReading Procedure Merchants
structure PastDue where
  amnestyWasAvailable : Bool
  qualifyingNewInstallments : Bool
  ftbOtherDeemedPaid19733a4 : Bool
  existingAgreementAtStart : Bool
  withinOldAgreement : Bool
  participated : Bool
  coveredInterestThroughProgramLastDay : Nat
  ftbClaimsPenaltyCalculationError : Bool
def existing (income : Bool) (x : PastDue) :=
  x.existingAgreementAtStart && !x.participated && (!income || x.withinOldAgreement)
def surcharge (income : Bool) (x : PastDue) :=
  if !x.amnestyWasAvailable || x.qualifyingNewInstallments || existing income x ||
       (income && x.ftbOtherDeemedPaid19733a4) then 0 else nearest x.coveredInterestThroughProgramLastDay 50
def initialSales : Article "CA:7075" := ⟨onFacts (existing false)⟩
def initialIncome : Article "CA:19738" := ⟨onFacts (existing true)⟩
def penaltySales : Article "CA:7074" := ⟨onFacts (surcharge false)⟩
def penaltyIncome : Article "CA:19777.5" :=
  ⟨onFacts (fun x => (surcharge true x,x.ftbClaimsPenaltyCalculationError,
    "Additional. Outside normal deficiency process. Refund claims only for improper penalty calculation."))⟩
def noAmnestyInterest : Article "CA:19734" :=
  ⟨direct (fun filedRefundDays : Nat × Nat => withinDays filedRefundDays.1 180 filedRefundDays.2)
    (fun _ => "No interest on credited or refunded overpayment shown")⟩
def amnestyGuide : Article "CA:19735" :=
  ⟨onFacts (fun underThisChapter : Bool =>
    (underThisChapter,"FTB implementing guidance permitted. Gov Code rulemaking Chapter 3.5 excluded."))⟩
-- The printed §19735 contains only (a) and (b). Do not fabricate (c).
def extraGuidance (practical : Bool) : Decision String := if practical then .review else .outside
def amnestyForms : Article "CA:7076" :=
  ⟨onFacts (fun feasiblePractical => ("Board shall issue forms and instructions",extraGuidance feasiblePractical))⟩
def promotion : Article "CA:7077" :=
  ⟨onFacts (fun similarFTBProgram : Bool => ("Adequately publicize and maximize participation",similarFTBProgram))⟩
def letters (practicable : Bool) :=
  (practicable,"Reasonable identification efforts. Missing or inaccurate notice does not bar participation or itself abate the penalty.")
def salesLetters : Article "CA:7078" :=
  ⟨direct (fun feasiblePractical : Bool => feasiblePractical) letters⟩
def informTaxpayer : Article "CA:19736" :=
  ⟨onFacts (fun x => ("Outreach including increased penalties",letters x))⟩
theorem unresolved_crossref (x : Bool) (result : String) :
    extraGuidance x ≠ .effect result := by cases x <;> simp [extraGuidance]
end TaxLaw.TraderRights
