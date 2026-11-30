import TaxLaw.FranchiseRightsAdministration
import TaxLaw.FiledStatements
import TaxLaw.CompromiseEnforcement
namespace TaxLaw.StateProcedureLaw
open Lean CodeConstructionLaw
open California (Date)
structure ProsecutionStatus where
  conviction : Bool
  investigationCostsCents : Nat
  prosecutionCostsCents : Nat
  prosecutorRequestsFTBCounsel : Bool
  deriving Repr, ToJson, FromJson
def sanctionLimit (applies : Bool) (ceilingDollars : Nat) (msg : String) :=
  directRow applies msg ++ [clause applies False (Effect.cents (100*ceilingDollars))]
def civilPenaltyRecovery (applies : Bool) (s : ProsecutionStatus) :=
  directRow applies "Recover the penalty for the People in a court of competent jurisdiction." ++
    directRow (applies && s.prosecutorRequestsFTBCounsel) "FTB counsel may assist the prosecutor at the criminal trial."
def prosecutionCosts (applies investigate : Bool) (s : ProsecutionStatus) :=
  let cost := s.prosecutionCostsCents + (if investigate then s.investigationCostsCents else 0)
  directRow applies (if investigate then "Plus investigation and prosecution costs." else "Plus prosecution costs.") ++
    [clause applies False (Effect.cents cost)]
def yearMisdemeanor (offense investigation : Bool) (maxDollars : Nat) (s : ProsecutionStatus) :=
  let sentenced := offense && s.conviction
  directRow offense "Misdemeanor on these elements." ++
    sanctionLimit sentenced maxDollars "Maximum fine. Up to one year imprisonment or both at the court's discretion." ++
    prosecutionCosts sentenced investigation s

structure IncomeFailure where
  dutyUnderActOrLawfulBoardRequirement : Bool
  requiredReturnsOrInformationMissed : Nat
  defaultPeriodMonths : Nat
  madeSignedVerifiedOrSuppliedFalseOrFraudulentItem : Bool
  resultingEstimatedDelinquencyCents : Nat
  helpedOrCounseledIncomeOrFranchiseEvasion : Bool
  byOmissionOrFalseReturnStatementOrInformation : Bool
  obligatedToPayEstimateOrTaxAtThatTime : Bool
  willfullyMissedPayment : Bool
  mentalIncompetenceDementiaAlzheimersOrSimilar : Bool
  corporatePresidentOrCOO : Bool
  caseStatus : ProsecutionStatus
  deriving Repr, ToJson, FromJson
def nonfilingGround (x : IncomeFailure) :=
  x.dutyUnderActOrLawfulBoardRequirement && x.resultingEstimatedDelinquencyCents ≥ 1500000 &&
    ((x.requiredReturnsOrInformationMissed ≥ 2 && x.defaultPeriodMonths ≥ 24) ||
      x.madeSignedVerifiedOrSuppliedFalseOrFraudulentItem)
def helpingEvasion (x : IncomeFailure) :=
  x.helpedOrCounseledIncomeOrFranchiseEvasion && x.byOmissionOrFalseReturnStatementOrInformation
def deliberateDefault (x : IncomeFailure) := x.obligatedToPayEstimateOrTaxAtThatTime && x.willfullyMissedPayment
def omissionPenalty (x : IncomeFailure) := nonfilingGround x || helpingEvasion x || deliberateDefault x
def incomeMisdemeanor (x : IncomeFailure) := omissionPenalty x && !x.mentalIncompetenceDementiaAlzheimersOrSimilar
def incomeFailureRows (src : String) (x : IncomeFailure) : Plan Effect :=
  let penalty := omissionPenalty x
  ⟨src,[
    sanctionLimit penalty 5000 "Maximum penalty.",
    directRow (nonfilingGround x) "Repeated nonfiling or false return, statement or information with the requisite delinquency. Intent to evade unnecessary.",
    directRow (helpingEvasion x) "Covered assistance, advice, encouragement or counseling.",
    directRow (deliberateDefault x) "Willful failure to pay required tax or estimated tax when due.",
    civilPenaltyRecovery penalty x.caseStatus, yearMisdemeanor (incomeMisdemeanor x) true 5000 x.caseStatus ++
      directRow (penalty && x.mentalIncompetenceDementiaAlzheimersOrSimilar) "Excluded from the additional misdemeanor provision.",
    directRow x.corporatePresidentOrCOO "Presumed responsible for corporate filing or information under subdivision (a)."]⟩
def penalOmissionCase : IncomeFailure := ⟨true,2,24,false,1500000,false,false,false,false,true,true,⟨false,0,0,false⟩⟩
theorem filing_period_impairment_and_amount :
    let q := penalOmissionCase
    omissionPenalty q ∧ !incomeMisdemeanor q ∧ !omissionPenalty {q with defaultPeriodMonths := 23} ∧
    !omissionPenalty {q with resultingEstimatedDelinquencyCents := 1499999} ∧
    omissionPenalty {q with defaultPeriodMonths := 0, madeSignedVerifiedOrSuppliedFalseOrFraudulentItem := true} :=
  by decide +kernel

structure SpousalConsent where
  spouseNameOnReturnScheduleOrAttachmentOr18621_5eFile : Bool
  validOrdinaryConsent : Bool
  jointReturnDiseaseOrInjuryPreventingSignature : Bool
  oralConsent : Bool
  properNameSpousalLegendAndOwnSignature : Bool
  datedSignedStatementInReturn : Bool
  returnName : Bool
  taxableYear : Bool
  reasonForIncapacity : Bool
  consentAndTaxpayerAgentPenaltyResponsibility : Bool
  sameActPunishableUnderPenalCode : Bool
  status : ProsecutionStatus
  deriving Repr, ToJson, FromJson
def substitutionException (q : SpousalConsent) :=
  Proceedings.satisfiesException ⟨q.jointReturnDiseaseOrInjuryPreventingSignature,q.oralConsent,
    q.properNameSpousalLegendAndOwnSignature,q.datedSignedStatementInReturn,
    q.returnName && q.taxableYear && q.reasonForIncapacity && q.consentAndTaxpayerAgentPenaltyResponsibility⟩
def spousalViolation (p : SpousalConsent) :=
  p.spouseNameOnReturnScheduleOrAttachmentOr18621_5eFile && !p.validOrdinaryConsent && !substitutionException p
def spousalSignatureRows (src : String) (p : SpousalConsent) : Plan Effect :=
  let offense := spousalViolation p
  let joint := p.jointReturnDiseaseOrInjuryPreventingSignature
  let required := fun (item : Bool) msg =>
    directRow joint msg ++ [clause (joint && !item) False (Effect.review "Required statement item absent.")]
  ⟨src,[yearMisdemeanor offense true 5000 p.status,
    directRow (substitutionException p) "Oral consent, prescribed spousal signature and dated signed attachment satisfy the incapacity exception.",
    required p.returnName "Return name.",required p.taxableYear "Taxable year.",
    required p.reasonForIncapacity "Reason spouse cannot sign.",
    required p.consentAndTaxpayerAgentPenaltyResponsibility "Consent, responsibility for the return and penalty liability of taxpayer and any agent.",
    directRow offense "Other penalties including Penal Code section 470 generally cumulative." ++
      directRow (offense && p.sameActPunishableUnderPenalCode) "Do not punish the same act or omission under multiple provisions."]⟩
def signingCase : SpousalConsent := ⟨true,false,true,true,true,true,true,true,true,true,true,⟨false,0,0,false⟩⟩
theorem signed_attachment_and_consent :
    !spousalViolation signingCase ∧ spousalViolation {signingCase with oralConsent := false} ∧
    spousalViolation {signingCase with taxableYear := false} := by decide +kernel
end TaxLaw.StateProcedureLaw
