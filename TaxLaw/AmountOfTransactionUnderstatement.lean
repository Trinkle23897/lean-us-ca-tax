import TaxLaw.ReadingEveryParagraph
import TaxLaw.ProofOfReasonableCause
import TaxLaw.FailureToDisclose
import TaxLaw.RelatedLoss
import TaxLaw.TaxProcedureDecisions
namespace TaxLaw.HouseholdCreditsLaw
open TaxLaw.CodeConstructionLaw (Norm clause Judgment judge three_judgments Plan sentence Judgments decidePlan coveredRows readPlan right_section_only claimAt decision_at every_effect_iff every_paragraph_answered Interpretation interpretationOf CoversSource every_answer_on_record)
open Lean
open TaxLaw.ReturnsAndCollectionLaw (resolve permits Resolution casesFor resolve_by_cases prescribed_effect)
-- References in 19164.5(b)(2) are to the highest applicable rate,
-- independently of the tax actually saved. For the personal calculation
-- use an expressly selected 17041 rate. Check article XIII §36 and
-- 17043(b) when establishing that Part 10.2 rate.
inductive RateAuthority where
  | personal (part10HighestBps : Nat)
  | company (financial : Bool)
  deriving Repr,ToJson,FromJson

def topTransactionRate (ca : Bool) : RateAuthority → Nat
  | .personal bps => if ca then bps else 3700
  | .company bank => if ca then (California.Enterprise.cRate bank).toNat else 2100

-- These are disjoint differences attributable to the portion. Loss
-- reductions are measured before section 1211 and excluded from the first
-- component. Credit decrease is net within the relevant subtitle or Part.
structure BasisChanges where
  ordinaryIncreaseCents : Nat
  excessDeductionReductionCents : Nat
  capitalLossReductionCents : Nat
  aggregateCreditDecreaseCents : Nat
  deriving Repr,ToJson,FromJson,DecidableEq

def affectedIncome (c : BasisChanges) := c.ordinaryIncreaseCents +
     c.excessDeductionReductionCents+c.capitalLossReductionCents

-- Use day indices on the same calendar. The day of contact itself
-- is included. A regulatory exception can change 6662A(e)(3).
structure Reassessment where
   original : BasisChanges
   amended : Option (Nat × BasisChanges)
   examinationContact : Option Nat
   otherCutoff : Option Nat
   regulationPermits : Bool
   deriving Repr,ToJson,FromJson

def timelyChange (day : Nat) (contact other : Option Nat) :=
   contact.all (day≤·) && other.all (day≤·)

def changesToCount (c : Reassessment) : BasisChanges :=
   match c.amended with
   | none => c.original
   | some (day,update) =>
     if c.regulationPermits || timelyChange day c.examinationContact c.otherCutoff then update else c.original

structure EconomicSubstance where
   assessedFederalB6 : Bool
   federalAssessmentClearlyErroneous : Bool
   adjustmentForLackDetermined : Bool
   lossDeductionCreditDeniedOrIncomeAdded : Bool
   validNontaxCaliforniaBusinessPurpose : Bool
   benefitsDeniedForLackUnderModified7701o : Bool
   detailsInReturnOrAttached : Bool
   taxYear : Nat
   disclosedApplicableLegacyId : Bool
   proposedAssessmentSent : Bool
   amendmentAppliesToNotice : Bool
   chiefCounselCompromiseCents : Option Nat
   deriving Repr,ToJson,FromJson

def lack19774 (q : EconomicSubstance) :=
   q.lossDeductionCreditDeniedOrIncomeAdded && (q.adjustmentForLackDetermined || !q.validNontaxCaliforniaBusinessPurpose)
def requires19774 (q : EconomicSubstance) :=
   q.amendmentAppliesToNotice && (q.assessedFederalB6 || lack19774 q || q.benefitsDeniedForLackUnderModified7701o)
def adequate19774 (q : EconomicSubstance) :=
   q.detailsInReturnOrAttached || (q.taxYear<2003 && q.disclosedApplicableLegacyId)
def mayReduce19774 (q : EconomicSubstance) :=
   q.proposedAssessmentSent && (!q.assessedFederalB6 || q.federalAssessmentClearlyErroneous)

structure DisputedPortion where
   deal : Designation
   returnOtherThan6020b : Bool
   significantAvoidancePurposeHere : Bool
   kind : RateAuthority
   basis : Reassessment
   cause : CauseEvidence
   fraudPenaltyHere : Bool
   gross6662hHere : Bool
   nondisclosed6662iHere : Bool
   economic : EconomicSubstance
   stateRelief : Rescission
   deriving Repr,ToJson,FromJson

-- Intermediate amounts are exact numerators in 1/10,000 cent units.
-- Penalties multiply by integral percent and use a denominator of 1,000,000.
def amountAtHighest (ca : Bool) (x : DisputedPortion) :=
   let c := changesToCount x.basis
   affectedIncome c * topTransactionRate ca x.kind + 10000*c.aggregateCreditDecreaseCents

def isRelevantDeal (ca : Bool) (x : DisputedPortion) :=
   listedDeal ca x.deal || (reportableDeal ca x.deal && x.significantAvoidancePurposeHere)

def otherPortionFine (ca : Bool) (x : DisputedPortion) :=
    x.fraudPenaltyHere || x.gross6662hHere || (!ca && x.nondisclosed6662iHere) ||
      (ca && requires19774 x.economic)

def reportableAmount (ca : Bool) (x : DisputedPortion) :=
   if x.returnOtherThan6020b && isRelevantDeal ca x && !otherPortionFine ca x
   then amountAtHighest ca x else 0
def reportableRate (x : DisputedPortion) := if adequate6664 x.cause then 20 else 30

def accuracyOnDeal (ca : Bool) (x : DisputedPortion) :=
   let relief := x.stateRelief
   if reportableDefense x.cause then 0 else
   let gross := reportableAmount ca x * reportableRate x
   if ca && discretionAllowed true (listedDeal true x.deal) relief && relief.authorizedDecisionMaker
   then gross - 250000*relief.grantedQuarterCents.getD 0 else gross

def noneconomicAmount (x : DisputedPortion) :=
   if requires19774 x.economic then amountAtHighest true x else 0

def noneconomicFine (x : DisputedPortion) :=
   let e := x.economic
   let assessed := noneconomicAmount x * (if adequate19774 e then 20 else 40)
   if mayReduce19774 e then assessed-1000000*e.chiefCounselCompromiseCents.getD 0 else assessed

theorem no_duplicate_california_sanction (x : DisputedPortion) :
    noneconomicFine x=0 ∨ accuracyOnDeal true x=0 := by
  by_cases h : requires19774 x.economic
  · right
    simp [accuracyOnDeal,reportableAmount,otherPortionFine,h]
  · left
    simp [noneconomicFine,noneconomicAmount,h]

def substantiveDeal : EconomicSubstance :=
  ⟨false,false,false,true,true,false,false,2025,false,true,true,none⟩
def companyControversy (substance : Bool) : DisputedPortion :=
  ⟨⟨true,true,false,false⟩,true,false,.company false,
   ⟨⟨1000000,0,0,0⟩,none,none,none,false⟩,weakCause,false,false,false,
     {substantiveDeal with validNontaxCaliforniaBusinessPurpose:=substance},noRescission⟩

theorem corporate_controversy :
  accuracyOnDeal false (companyControversy true)=63000*1000000 ∧
  accuracyOnDeal true (companyControversy true)=26520*1000000 ∧
  accuracyOnDeal true (companyControversy false)=0 ∧
  noneconomicFine (companyControversy false)=35360*1000000 := by decide +kernel
end TaxLaw.HouseholdCreditsLaw
