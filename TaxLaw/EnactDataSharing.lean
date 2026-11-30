import TaxLaw.StatuteResult
import TaxLaw.AgencyRecords
import TaxLaw.PublicTaxData

namespace TaxLaw.SectionDecisionsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)
open SectionRule (governed asserted)

inductive EnactDataSharingInput where
  | readCA_19544 («selectionStandardsOrInputs» : Bool) («seriousImpairmentFound» : Bool)
  | readCA_19546_5 («otherwiseHasOrHadAccess» : Bool) («listedLegislativeRecipient» : Bool) («believesPossibleBoardMisconductMaladministrationOrAbuse» : Bool)
  | readCA_19552 («otherwiseAuthorizedHere» : Bool) («recipientLawAdministration» : Bool)
  | readCA_19560_5 («matching19266» : Bool) («designatedInstitutionOrAgent» : Bool)
  | readCA_19567 («listedCollection» : Bool) («coveredPenaltyAppeals» : Bool)
  deriving Repr, ToJson, FromJson

inductive EnactDataSharingValue where
  | instruction (value : SourceReading.Decision (String))
  deriving Repr, ToJson, DecidableEq

def enactDataSharingPlan : EnactDataSharingInput → Plan EnactDataSharingValue
  | .readCA_19544 x1 x2 =>
    ⟨"19544",[SingleDecisionsLaw.singleArticle DataSharing.noCompulsion.rule .instruction
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) (x1,x2))]⟩
  | .readCA_19546_5 x1 x2 x3 =>
    ⟨"19546.5",[SingleDecisionsLaw.singleArticle DataSharing.reportAbuse.rule .instruction
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) (x1,x2,x3))]⟩
  | .readCA_19552 x1 x2 =>
    ⟨"19552",[SingleDecisionsLaw.singleArticle DataSharing.purposeLimits.rule .instruction
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) (x1,x2))]⟩
  | .readCA_19560_5 x1 x2 =>
    ⟨"19560.5",[SingleDecisionsLaw.singleArticle DataSharing.financialMatch.rule .instruction
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) (x1,x2))]⟩
  | .readCA_19567 x1 x2 =>
    ⟨"19567",[SingleDecisionsLaw.singleArticle DataSharing.calSavers.rule .instruction
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) (x1,x2))]⟩

def enactDataSharingRule := readPlan enactDataSharingPlan
theorem enactDataSharing_cases (k : String) (x : EnactDataSharingInput) (v : Judgments EnactDataSharingValue) :
    resolve (enactDataSharingRule k) x = some v ↔ permits (enactDataSharingRule k) x v :=
  prescribed_effect _ _ _
end TaxLaw.SectionDecisionsLaw
