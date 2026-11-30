import TaxLaw.ReadingEveryParagraph
import TaxLaw.SizeOfIncomeUnderstatement
import TaxLaw.TaxProcedureDecisions
namespace TaxLaw.HouseholdCreditsLaw
open TaxLaw.CodeConstructionLaw (Norm clause Judgment judge three_judgments Plan sentence Judgments decidePlan coveredRows readPlan right_section_only claimAt decision_at every_effect_iff every_paragraph_answered Interpretation interpretationOf CoversSource every_answer_on_record)
open Lean
open TaxLaw.ReturnsAndCollectionLaw (resolve permits Resolution casesFor resolve_by_cases prescribed_effect)
inductive DisputedItems where
 | reportableShortUS (portion : DisputedPortion) (others : IncomeComparison)
 | reportableShortCA (portion : DisputedPortion) (others : IncomeComparison)
 | lacksSubstance (portion : DisputedPortion)
 deriving Repr,ToJson,FromJson

def addToComparison (x : DisputedPortion) (q : IncomeComparison) :=
  {q with disputes:=x::q.disputes}

def penaltyForDispute : DisputedItems → Plan ComputationEffect
 | .reportableShortUS x others =>
   let relevant := x.returnOtherThan6020b && isRelevantDeal false x
   let amount := reportableAmount false x
   let visited := addToComparison x others
   let diff := changesToCount x.basis
   let rate := topTransactionRate false x.kind
   ⟨"US:6662A",[
    [clause (relevant ∧ amount>0) (reportableDefense x.cause) (.fractionCents (accuracyOnDeal false x) 1000000)],
    [clause True False (.found (relevant))],
    [clause relevant False (.fractionCents amount 10000)],
    [clause relevant False (.fractionCents (rate*affectedIncome diff) 10000)],
    [clause relevant False (.cents (affectedIncome diff))],
    [clause relevant False (.basisPoints rate)],
    [clause relevant False (.cents diff.aggregateCreditDecreaseCents)],
    [clause relevant False (.cents (Int.ofNat (diff.excessDeductionReductionCents + diff.capitalLossReductionCents)))],
    [clause True False (.found (isRelevantDeal false x))],
    [clause True False (.found (listedDeal false x.deal))],
    [clause True False (.found (reportableDeal false x.deal && !listedDeal false x.deal && x.significantAvoidancePurposeHere))],
    [clause (amount>0) False (.basisPoints (100*reportableRate x))],
    [clause True False (.refer "Use section 6707A(c) definitions.")],
    [clause True False (.found (isSubstantial false visited))],
    [clause True False (.fractionCents (combinedGap false visited) 10000)],
    [clause True False (.cents (ordinaryChargeBase false visited))],
    [clause x.fraudPenaltyHere False .noPenalty],
    [clause (x.gross6662hHere ∨ x.nondisclosed6662iHere) False .noPenalty],
    [clause (x.basis.amended.any (fun p => !timelyChange p.1 x.basis.examinationContact x.basis.otherCutoff)) x.basis.regulationPermits (.duty "Disregard the amendment after the earlier cutoff.")]]⟩
 | .reportableShortCA x others =>
    let relevant := x.returnOtherThan6020b && isRelevantDeal true x
    let visited := addToComparison x others
    let hasOther := requires19774 x.economic
    ⟨"19164.5",[
    [clause relevant (otherPortionFine true x ∨ reportableDefense x.cause) (.fractionCents (accuracyOnDeal true x) 1000000)],
    [clause relevant hasOther (.fractionCents (reportableAmount true x) 10000)],
    [clause relevant False (.basisPoints (topTransactionRate true x.kind))],
    [clause relevant False (.cents (changesToCount x.basis).aggregateCreditDecreaseCents)],
    [clause True False (.found (isRelevantDeal true x))],
    [clause True False (.fractionCents (combinedGap true visited) 10000),
     clause True False (.cents (ordinaryChargeBase true visited))],
    [clause hasOther False .noPenalty],
    [clause True False (.found (discretionAllowed true (listedDeal true x.deal) x.stateRelief)),
     clause True False (.refer "Apply section 19772(f) rescission and finality.")]]⟩
 | .lacksSubstance x =>
    let e := x.economic
    let active := requires19774 e
    let explained := adequate19774 e
    ⟨"19774",[
    [clause active False (.fractionCents (noneconomicFine x) 1000000),
     clause active explained (.basisPoints 4000)],
    [clause (active ∧ explained) False (.basisPoints 2000)],
    [clause (e.taxYear<2003 ∧ e.disclosedApplicableLegacyId) False (.found true)],
    [clause True False (.found (active))],
    [clause active False (.fractionCents (noneconomicAmount x) 10000)],
    [clause True False (.found (lack19774 e || e.benefitsDeniedForLackUnderModified7701o))],
    [clause True False (.found (lack19774 e))],
    [clause True False (.found (e.benefitsDeniedForLackUnderModified7701o))],
    [clause True False (.duty "Test economic position and purpose without state income tax effects.")],
    [clause True False (.duty "Treat related federal and local tax effects as state income tax effects.")],
    [clause (active ∧ mayReduce19774 e) False (.duty "Only the FTB Chief Counsel may compromise all or part after proposed assessment.")],
    [clause True False (.refer "Sole discretion, nondelegable.")],
    [clause True False (.refer "No administrative or judicial review of this determination.")],
    [clause (e.assessedFederalB6 ∧ active) False (.duty "Impose the corresponding state penalty."),
     clause (e.assessedFederalB6 ∧ active) e.federalAssessmentClearlyErroneous (.duty "Abatement barred.")],
    [clause True False (.found (e.amendmentAppliesToNotice)),
     clause (¬e.amendmentAppliesToNotice) False (.refer "Use the version applicable on the notice mailing date.")]]⟩

theorem after_contact (c : Reassessment) (originalDay late : Nat) (v : BasisChanges)
   (h : originalDay<late) :
   changesToCount {c with amended:=some (late,v), examinationContact:=some originalDay, regulationPermits:=false} =
     c.original := by simp [changesToCount,timelyChange,Nat.not_le.mpr h]

theorem test_includes_special_amount :
  let q := addToComparison (companyControversy false) (corpShortfall 170000)
  isSubstantial true q ∧ ordinaryChargeBase true q=170000 := by decide +kernel


abbrev DisputedItemsOutcome := Judgments ComputationEffect
abbrev disputedAmountRule := readPlan penaltyForDispute

theorem disputedAmount_cases (k : String) (x : DisputedItems) (v : DisputedItemsOutcome) :
    resolve (disputedAmountRule k) x=some v ↔ permits (disputedAmountRule k) x v :=
  prescribed_effect (disputedAmountRule k) x v
end TaxLaw.HouseholdCreditsLaw
