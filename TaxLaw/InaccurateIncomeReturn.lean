import TaxLaw.ReadingEveryParagraph
import TaxLaw.OneAccuracyPenalty
import TaxLaw.TaxProcedureDecisions
namespace TaxLaw.HouseholdCreditsLaw
open TaxLaw.CodeConstructionLaw (Norm clause Judgment judge three_judgments Plan sentence Judgments decidePlan coveredRows readPlan right_section_only claimAt decision_at every_effect_iff every_paragraph_answered Interpretation interpretationOf CoversSource every_answer_on_record)
open Lean
open TaxLaw.ReturnsAndCollectionLaw (resolve permits Resolution casesFor resolve_by_cases prescribed_effect)
inductive Inaccuracy where
  | ordinaryIRS (x : AccuracyPortion)
  | ordinaryFTB (x : AccuracyPortion) (otherFraud : Option FraudEvidence)
  | teacherCreditPeriod (x : IncomeComparison)
  deriving Repr,ToJson,FromJson

-- Results for factual elements in a position list report whether any
-- item has that property. Position eligibility itself is always tested
-- on a single item before reducing the understatement.
def accuracyPlan : Inaccuracy → Plan ComputationEffect
  | .ordinaryIRS x =>
    let i := x.income
    let k := i.threshold
    let corp := corporateThreshold false k.filer
    let incorporated := k.filer  !=  .individual
    let v := x.value
    let testPos := i.positions.any
    ⟨"US:6662",[
    [clause (accuracyBase false x>0) False (.fractionCents (accuracyNumerator false x) 100),
     clause (¬k.starts.valid) False .needProperInputs],
    [clause True False (.found (extraAccuracyGround false x || separateIncomeBase false x>0))],
    [clause True False (.found (neglect6662 x))],
    [clause True False (.found (isSubstantial false i))],
    [clause True False (.found (chapterTest k.filer false v))],
    [clause True False (.found (pensionTest false v))],
    [clause True False (.found (successionTest false v))],
    [clause True False (.found (x.cause.noneconomic6662b6))],
    [clause True False (.found (undisclosedAsset x))],
    [clause True False (.found (x.inconsistency1014f))],
    [clause True False (.found (x.overstated170p))],
    [clause True False (.found (easement false x))],
    [clause (reservedForOther false x) False .noPenalty],
    [clause True False (.found (x.lackOfReasonableAttempt)),
     clause True False (.found (x.carelessRecklessOrIntentionalDisregard))],
    [clause (¬corp) False (.fractionCents (substantialLimit false k) 10000)],
    [clause (¬corp) False (.fractionCents (percentThreshold false k) 10000)],
    [clause (¬corp) False (.cents 500000)],
    [clause corp False (.fractionCents (substantialLimit false k) 10000)],
    [clause corp False (.fractionCents (firstLimit false k) 10000)],
    [clause corp False (.cents 1000000000)],
    [clause (¬corp ∧ k.deduction199A) (enhancedReview k) (.basisPoints 500)],
    [clause True False (.cents (originalGap i))],
    [clause True False (.cents i.requiredWithoutSpecialItems)],
    [clause True False (.cents (i.shownWithoutSpecialItems-Int.ofNat (rebates6211 i.rebates)))],
    [clause True False (.fractionCents (specialGap false i) 10000)],
    [clause True False (.cents (protectedPositions i)),
     clause True False (.cents (ordinaryGap false i))],
    [clause True False (.found (testPos (fun p => !sheltered p && p.substantialAuthority)))],
    [clause True False (.found (testPos (fun p => !sheltered p && p.adequatelyDisclosed && basisAccepted incorporated p)))],
    [clause True False (.found (testPos (fun p => p.adequatelyDisclosed)))],
    [clause True False (.found (testPos (fun p => basisAccepted incorporated p)))],
    [clause True False (.found (testPos (fun p => incorporated && p.multiPartyFinancingNotClearlyReflectingCorporateIncome)))],
    [clause (testPos sheltered) False (.duty "Exclude shelter items from authority and disclosure reductions.")],
    [clause True False (.found (testPos sheltered))],
    [clause True False (.found (testPos (fun p => p.shelterForm == some .entity)))],
    [clause True False (.found (testPos (fun p => p.shelterForm == some .investmentPlan)))],
    [clause True False (.found (testPos (fun p => p.shelterForm == some .otherArrangement)))],
    [clause True False (.found (testPos (fun p => p.significantTaxAvoidancePurpose)))],
    [clause True False (.duty "If Treasury lists positions lacking the indicated 6662, 6664 and 6694 standards, publish in the Federal Register or IRB.")],
    [clause True False (.found (chapterTest k.filer false v))],
    [clause True False (.found (propertyTest false v))],
    [clause True False (.found (priceTest false v))],
    [clause True False (.found (netViolation false v))],
    [clause True False (.found (exceedsFloor k.filer v)),
     clause True False (.cents (valuationFloor k.filer))],
    [clause True False (.cents (testable482 v))],
    [clause True False (.cents v.annualNet482Cents)],
    [clause True False (.cents (ignored482 v))],
    [clause True False (.found (v.adjustments.any (fun p => p.reasonableSpecifiedMethod && backedMethod p)))],
    [clause True False (.found (v.adjustments.any (fun p => p.reasonableSpecifiedMethod)))],
    [clause True False (.found (v.adjustments.any (fun p => p.contemporaneousMethodAndReasonablenessDocumentation)))],
    [clause True False (.found (v.adjustments.any (fun p => methodSupplied p)))],
    [clause True False (.found (v.adjustments.any (fun p => p.noAdequateSpecifiedMethodAlternativeClearlyReflects && backedMethod p)))],
    [clause True False (.found (v.adjustments.any (fun p => p.noAdequateSpecifiedMethodAlternativeClearlyReflects)))],
    [clause True False (.found (v.adjustments.any (fun p => p.contemporaneousMethodAndReasonablenessDocumentation)))],
    [clause True False (.found (v.adjustments.any (fun p => methodSupplied p)))],
    [clause True False (.found (v.adjustments.any (fun p => foreignTransfer p)))],
    [clause v.regularTaxUsesDifferentBase False (.duty "Use the regular tax base as taxable income for the net adjustment.")],
    [clause (v.applicable482Portion.any (fun p => !except482 p)) False (.duty "No reasonable cause for this net adjustment portion.")],
    [clause True False (.found (v.actuarialPension404a1or2.any (tooHigh 200)))],
    [clause True False (.found (pensionTest false v))],
    [clause True False (.found (v.estateGiftValue.any (tooLow 65)))],
    [clause True False (.found (successionTest false v))],
    [clause (grossInaccuracy false x) False (.basisPoints 4000)],
    [clause True False (.found (grossInaccuracy false x))],
    [clause True False (.found (chapterTest k.filer true v))],
    [clause True False (.found (propertyTest true v))],
    [clause True False (.found (priceTest true v))],
    [clause True False (.found (v.relatedPrice.any (tooHigh 400)))],
    [clause True False (.found (v.relatedPrice.any (tooLow 25)))],
    [clause True False (.found (netViolation true v))],
    [clause True False (.found (decide (testable482 v>2000000000)))],
    [clause True False (.found (decide (100*testable482 v>20*v.grossReceiptsCents)))],
    [clause True False (.found (pensionTest true v))],
    [clause True False (.found (successionTest true v))],
    [clause True False (.found (easement false x))],
    [clause (lateEconomic x) False (.basisPoints 4000)],
    [clause True False (.found (lateEconomic x))],
    [clause (x.economicDisclosureCorrection.any (fun d => !timelyChange d x.contacted x.regulatoryCutoff)) False (.duty "Ignore amendment or supplement after the earlier cutoff.")],
    [clause (undisclosedAsset x) False (.cents x.underpaidHereCents)],
    [clause True False (.found (undisclosedAsset x))],
    [clause (undisclosedAsset x) False (.basisPoints 4000)],
    [clause True False (.found (x.inconsistency1014f))],
    [clause x.overstated170p False (.basisPoints 5000)],
    [clause True False (.found (enhancedReview k))],
    [clause (enhancedReview k) False (.basisPoints 100)],
    [clause (enhancedReview k) False (.duty "Disregard the 199A percentage substitution.")],
    [clause True False (.found (k.ratioOverstatement  !=  .notDisallowed))]]⟩
  | .ordinaryFTB x f =>
    let i := x.income
    let k := i.threshold
    let s := x.state
    let corp := corporateThreshold true k.filer
    let inPart := available19164 x
    ⟨"19164",[
    [clause (inPart ∧ accuracyBase true x>0) False (.fractionCents (accuracyNumerator true x) 100),
     clause (¬k.starts.valid ∨ ¬s.returnFiled.valid ∨ ¬s.proposedAssessment.valid) False .needProperInputs],
    [clause (historicalDoubling x) False (.basisPoints 4000)],
    [clause True False (.found (k.starts.year<2003 && s.auditProtestAppealSettlementOrCaseAtOpening))],
    [clause True False (.found (inPart))],
    [clause True False (.found (decide (k.starts.year≥1990)))],
    [clause True False (.found (decide (s.proposedAssessment.stamp>19910716)))],
    [clause s.includedInCombinedReport25101or25110 False (.cents s.amountRequiredInCombinedReportCents)],
    [clause corp False (.fractionCents (substantialLimit true k) 10000),
     clause True False (.found (isSubstantial true i))],
    [clause corp False (.fractionCents (firstLimit true k) 10000)],
    [clause corp False (.cents 500000000)],
    [clause True False (.cents (ordinaryGap true i))],
    [clause True False (.found (decide (s.returnFiled.year≥2010)))],
    [clause True False (.found (decide (s.returnFiled.year≥2024)))],
    [clause True False (.duty "FTB may list suspect positions for 6662, 6664 and 6694. Publish through notices or published positions and list transactions online.")],
    [clause f.isSome False (.fractionCents (3*((f.map fraudBase).getD 0)) 4)],
    [clause True False (.found (causeAgainstAccuracy true x))],
    [clause True False (.found (decide (s.returnFiled.year≥2010)))],
    [clause True False (.found (decide (s.returnFiled.year≥2010)))],
    [clause x.cause.noneconomic6662b6 False (.refer "Use 19774(e) in place of 6662(b)(6).")],
    [clause (lateEconomic x) False (.refer "6662(i) applies only for 19774(e).")],
    [clause True False (.refer "Apply 6665 subject to state exceptions.")],
    [clause True False (.found (decide (s.proposedAssessment.stamp≥20120101)))]]⟩
  | .teacherCreditPeriod x =>
    ⟨"19164.1",[
       [clause (teacher2000 x>0) False (.cents (teacher2000 x))],
       [clause x.threshold.starts.valid False (.found (x.threshold.starts.year==2000))]]⟩

def educationAdjustment (year : Nat) : IncomeComparison :=
  let q := corpShortfall 600000
  {q with threshold:=⟨⟨year,1,1⟩,.individual,2000000,false,.notDisallowed⟩, teacher17052_2Cents:=150000}

theorem single_teacher_year :
   ordinaryGap true (educationAdjustment 2000)=450000 ∧
     ordinaryGap true (educationAdjustment 2001)=600000 := by decide +kernel


abbrev InaccuracyOutcome := Judgments ComputationEffect
abbrev incomeAccuracyRule := readPlan accuracyPlan

theorem incomeAccuracy_cases (k : String) (x : Inaccuracy) (v : InaccuracyOutcome) :
    resolve (incomeAccuracyRule k) x=some v ↔ permits (incomeAccuracyRule k) x v :=
  prescribed_effect (incomeAccuracyRule k) x v
end TaxLaw.HouseholdCreditsLaw
