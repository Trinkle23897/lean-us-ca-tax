import TaxLaw.ParagraphJudgments
import TaxLaw.BoardOpinions
import TaxLaw.TaxProcedureDecisions
namespace TaxLaw.CodeConstructionLaw
open Lean
open TaxLaw.ReturnsAndCollectionLaw (resolve permits Resolution casesFor resolve_by_cases prescribed_effect)
open California (Date)

structure FilmInquiry where
  specifiedAdditionalInformationNeeded : Bool
  informationReceivedUnderSection : Bool
  statisticsForTheseReportsFromThisInformation : Bool
  protectsTaxpayersReportsAndReturns : Bool
  concealsDeductibleDividendPercentages : Bool
  deriving Repr, ToJson, FromJson

inductive Studies where
 | consolidateAdministration (infoRequested : Bool)
 | originalFilm840 (facts : FilmInquiry)
 | originalFilm841 (facts : FilmInquiry)
 | filmAndDiversity (facts : FilmInquiry)
 | historicCredits (year : Nat)
 deriving Repr, ToJson, FromJson

inductive StudyDecision where
 | analystStudiesRemittancesCashieringAndMailOfFTBBoardEDD
 | agenciesAssistAndSupplyShortAndLongFiscalEvaluation
 | submitAllRequestedDataBy (d : Date)
 | compareFeasibleBenefitsWithAvailableDataAndReasonableAssumptions
 | eliminationOfDuplicationAndFragmentation | technologyAndScaleEfficiency | stateInterestEarnings
 | cashieringIncludesReceiptBatchingBalancingAndDeposit
 | reportRecommendationsAndConsiderationsToLegislatureBy (d : Date)
 | reportEconomicsAndAdministration (credits : List String) (due : Date)
 | sendToAssemblyRevenueSenateGovernanceAndPublic
 | mayRequestAndReceiveFilmCommissionG (credits : List String)
 | mayRequestAndReceiveFTBTransfersC (credits : List String)
 | mayRequestAndReceive6902_5cg (fromCDTFAUsing2020Chapter8 : Bool)
 | reportWorkforceDiversityAndEfficacyWithExtraPercentages (workforce efficacy : List String) (due : Date)
 | filmTaxFTBEDDAndRelevantAgenciesMustSupply (notwithstanding19542 : Bool)
 | protectUnder7056_7056_5_19542_UI1094AndAgencyRules
 | mayPublishClassifiedStatistics
 | annualReviewWithTaxCreditCommitteeAndPreservationOffice
 | analyzeDemandProjectTypesAndUsesJobsAndEconomicImpact (credits : List String)
 | repealed (onDate : Date)
 deriving Repr, ToJson, DecidableEq

def economicRows (later : Bool) (q : FilmInquiry) : List (List (Norm StudyDecision)) :=
  let credits := if later then ["17053.95","17053.98","23695","23698"] else ["17053.85","23685"]
  let sales := if later then "6902.5 (Stats. 2020, Ch. 8)" else "6902.5"
  let deadline : Date := if later then ⟨2023,5,1⟩ else ⟨2016,1,1⟩
  let first := [[clause True False (.reportEconomicsAndAdministration (sales::credits) deadline),
                 clause True False .sendToAssemblyRevenueSenateGovernanceAndPublic],
                [clause True False (.mayRequestAndReceiveFilmCommissionG credits)],
                [clause True False (.mayRequestAndReceiveFTBTransfersC credits)],
                [clause True False (.mayRequestAndReceive6902_5cg later)]]
  let workforce := if later then [[clause True False
       (.reportWorkforceDiversityAndEfficacyWithExtraPercentages credits ["17053.98","23698"] ⟨2025,5,1⟩),
       clause True False .sendToAssemblyRevenueSenateGovernanceAndPublic,
       clause True False (.mayRequestAndReceiveFilmCommissionG credits)]] else []
  first ++ workforce ++
     [[clause q.specifiedAdditionalInformationNeeded False
          (.filmTaxFTBEDDAndRelevantAgenciesMustSupply later)],
      [clause q.informationReceivedUnderSection False .protectUnder7056_7056_5_19542_UI1094AndAgencyRules],
      [clause (q.informationReceivedUnderSection ∧ q.statisticsForTheseReportsFromThisInformation)
          (¬q.protectsTaxpayersReportsAndReturns ∨ ¬q.concealsDeductibleDividendPercentages)
          .mayPublishClassifiedStatistics]]

def studies : Studies → Plan StudyDecision
 | .consolidateAdministration requested =>
    let always := fun v : StudyDecision => [clause True False v]
    ⟨"38",[always .analystStudiesRemittancesCashieringAndMailOfFTBBoardEDD,
             [clause True False .agenciesAssistAndSupplyShortAndLongFiscalEvaluation,
              clause requested False (.submitAllRequestedDataBy ⟨2004,7,1⟩)],
          always .compareFeasibleBenefitsWithAvailableDataAndReasonableAssumptions,
          always .eliminationOfDuplicationAndFragmentation,
          always .technologyAndScaleEfficiency,always .stateInterestEarnings,
          always .cashieringIncludesReceiptBatchingBalancingAndDeposit,
          always (.reportRecommendationsAndConsiderationsToLegislatureBy ⟨2004,11,1⟩)]⟩
 | .originalFilm840 q | .originalFilm841 q => ⟨"38.7", economicRows false q⟩
 | .filmAndDiversity q => ⟨"38.9", economicRows true q⟩
 | .historicCredits y => ⟨"38.10",[
      [clause (2021≤y) (2027≤y) .annualReviewWithTaxCreditCommitteeAndPreservationOffice,
       clause (2021≤y) (2027≤y)
         (.analyzeDemandProjectTypesAndUsesJobsAndEconomicImpact ["17053.91","23691"])],
      [clause (2027≤y) False (.repealed ⟨2027,1,1⟩)]]⟩

theorem film_duplicates_same (q : FilmInquiry) :
    studies (.originalFilm840 q)=studies (.originalFilm841 q) := rfl

theorem published_statistics_iff (q : FilmInquiry) :
   claimAt (decidePlan (studies (.filmAndDiversity q))) 7 0 =
     some (.enacted .mayPublishClassifiedStatistics) ↔
     q.informationReceivedUnderSection ∧ q.statisticsForTheseReportsFromThisInformation ∧
       q.protectsTaxpayersReportsAndReturns ∧ q.concealsDeductibleDividendPercentages := by
  rw [every_effect_iff]
  simp [claimAt,studies,economicRows,clause,and_assoc]

theorem credit_review_period (y : Nat) :
   claimAt (decidePlan (studies (.historicCredits y))) 0 0 =
      some (.enacted .annualReviewWithTaxCreditCommitteeAndPreservationOffice) ↔
        2021≤y ∧ y≤2026 := by
  rw [every_effect_iff]
  simp [studies,claimAt,clause]
  omega

abbrev StudiesOutcome := Judgments StudyDecision
abbrev mandatedStudiesRule := readPlan studies

theorem mandatedStudies_cases (k : String) (x : Studies) (v : StudiesOutcome) :
    resolve (mandatedStudiesRule k) x=some v ↔ permits (mandatedStudiesRule k) x v :=
  prescribed_effect (mandatedStudiesRule k) x v
end TaxLaw.CodeConstructionLaw
