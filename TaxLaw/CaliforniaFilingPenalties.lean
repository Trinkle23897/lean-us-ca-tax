import TaxLaw.InformationReportingCharges
import TaxLaw.FranchisePenaltyApproval
import TaxLaw.PenaltyOnWithholding
import TaxLaw.SavingsAndAppraisalCharges
namespace TaxLaw.StateProcedureLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

inductive ChallengesToStatePenaltiesQuestion where
  | ca19161 (facts : Title11Default)
  | ca19180 (facts : TaxPenaltyContest)
  | ca19187 (facts : FTBApproval)
  deriving Repr, ToJson, FromJson

def challengesToStatePenaltiesPlan : ChallengesToStatePenaltiesQuestion → Plan Effect
  | .ca19161 x => title11DefaultRows "19161" x
  | .ca19180 x => abusivePenaltyReviewRows "19180" x
  | .ca19187 x => penaltyApprovalRows "19187" x

abbrev challengesToStatePenaltiesRule := readPlan challengesToStatePenaltiesPlan
theorem challengesToStatePenalties_cases (key : String) (x : ChallengesToStatePenaltiesQuestion) (v : Judgments Effect) :
    resolve (challengesToStatePenaltiesRule key) x = some v ↔ permits (challengesToStatePenaltiesRule key) x v :=
  prescribed_effect _ _ _

inductive StatePreparerPenaltiesQuestion where
  | ca19166 (facts : PreparerCorrection)
  | ca19167 (facts : PreparationBreaches)
  | ca19168 (facts : Nat)
  | ca19170 (facts : List IndividualPreparerReturn)
  | ca19171 (facts : EntityPaperFailure)
  deriving Repr, ToJson, FromJson

def statePreparerPenaltiesPlan : StatePreparerPenaltiesQuestion → Plan Effect
  | .ca19166 x => statePreparerRows "19166" x
  | .ca19167 x => preparationBreachRows "19167" x
  | .ca19168 x => statePreparerProcess "19168" x
  | .ca19170 x => individualPaperRows "19170" x
  | .ca19171 x => entityPaperRows "19171" x

abbrev statePreparerPenaltiesRule := readPlan statePreparerPenaltiesPlan
theorem statePreparerPenalties_cases (key : String) (x : StatePreparerPenaltiesQuestion) (v : Judgments Effect) :
    resolve (statePreparerPenaltiesRule key) x = some v ↔ permits (statePreparerPenaltiesRule key) x v :=
  prescribed_effect _ _ _

inductive StateReportingPenaltiesQuestion where
  | ca19175 (facts : UnreportedCompensation)
  | ca19176 (facts : StatementToReduceWithholding)
  | ca19183 (facts : InformationCharges)
  | ca19184 (facts : List SavingsDefect)
  deriving Repr, ToJson, FromJson

def stateReportingPenaltiesPlan : StateReportingPenaltiesQuestion → Plan Effect
  | .ca19175 x => unreportedCompensationRows "19175" x
  | .ca19176 x => reducedWithholdingRows "19176" x
  | .ca19183 x => informationLiabilityRows "19183" x
  | .ca19184 x => savingsReportRows "19184" x

abbrev stateReportingPenaltiesRule := readPlan stateReportingPenaltiesPlan
theorem stateReportingPenalties_cases (key : String) (x : StateReportingPenaltiesQuestion) (v : Judgments Effect) :
    resolve (stateReportingPenaltiesRule key) x = some v ↔ permits (stateReportingPenaltiesRule key) x v :=
  prescribed_effect _ _ _

inductive ValuationAndCharityPenaltiesQuestion where
  | ca19185 (facts : AppraisalPenalty)
  | ca19186 (facts : IdentifiedDonation)
  deriving Repr, ToJson, FromJson

def valuationAndCharityPenaltiesPlan : ValuationAndCharityPenaltiesQuestion → Plan Effect
  | .ca19185 x => appraisalPenaltyRows "19185" x
  | .ca19186 x => falseUseRows "19186" x

abbrev valuationAndCharityPenaltiesRule := readPlan valuationAndCharityPenaltiesPlan
theorem valuationAndCharityPenalties_cases (key : String) (x : ValuationAndCharityPenaltiesQuestion) (v : Judgments Effect) :
    resolve (valuationAndCharityPenaltiesRule key) x = some v ↔ permits (valuationAndCharityPenaltiesRule key) x v :=
  prescribed_effect _ _ _

end TaxLaw.StateProcedureLaw
