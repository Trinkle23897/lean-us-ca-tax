import TaxLaw.ReadingEveryParagraph
import TaxLaw.FailureToDisclose
import TaxLaw.TaxProcedureDecisions
namespace TaxLaw.HouseholdCreditsLaw
open TaxLaw.CodeConstructionLaw (Norm clause Judgment judge three_judgments Plan sentence Judgments decidePlan coveredRows readPlan right_section_only claimAt decision_at every_effect_iff every_paragraph_answered Interpretation interpretationOf CoversSource every_answer_on_record)
open Lean
open TaxLaw.ReturnsAndCollectionLaw (resolve permits Resolution casesFor resolve_by_cases prescribed_effect)
-- Liability is evaluated per return. Gross income here ends immediately
-- before filing. The status threshold instead includes expected fees.
structure AdviserFailure where
  facts : AdviserFacts
  prior8264StillSufficientForState : Bool
  overdueOrLate : Bool
  falseOrIncomplete : Bool
  intentional : Bool
  preFilingGrossCents : Nat
  establishes19182cNoticeException : Bool
  relief : Rescission
  deriving Repr,ToJson,FromJson

def filingFineApplies (ca : Bool) (x : AdviserFailure) :=
  mustSend8918 ca x.facts && (x.overdueOrLate || x.falseOrIncomplete) &&
    !(ca && (x.prior8264StillSufficientForState || x.establishes19182cNoticeException))

def percentageOfFees (x : AdviserFailure) :=
  (if x.intentional then 3 else 2)*x.preFilingGrossCents

def filingFineGross (ca : Bool) (x : AdviserFailure) :=
  if !filingFineApplies ca x then 0
  else if listedDeal ca x.facts.deal then max (400*200000) (percentageOfFees x)
  else 400*50000

def filingFine (ca : Bool) (x : AdviserFailure) :=
  let original := filingFineGross ca x
  original - rescindedAmount ca (listedDeal ca x.facts.deal) x.relief original

theorem listed_adviser_floor (ca : Bool) (x : AdviserFailure)
    (h : filingFineApplies ca x) (k : listedDeal ca x.facts.deal) :
    400*200000 ≤ filingFine ca x := by
  simp only [filingFine,filingFineGross,h,k,Bool.not_true,Bool.false_eq_true,↓reduceIte,
    listed_cannot_rescind,Nat.sub_zero]
  exact Nat.le_max_left _ _

inductive AdviserPenalty where
  | adviserFailureIRS (details : AdviserFailure)
  | adviserFailureFTB (details : AdviserFailure)
  deriving Repr,ToJson,FromJson

def filingFailurePlan : AdviserPenalty → Plan DisclosureSanction
  | .adviserFailureIRS x =>
    let covered := mustSend8918 false x.facts
    let listed := listedDeal false x.facts.deal
    let active := filingFineApplies false x
    ⟨"US:6707",[
    [clause True False (.standardMet (covered))],
    [clause True False (.standardMet (covered && x.overdueOrLate))],
    [clause True False (.standardMet (covered && x.falseOrIncomplete))],
    [clause active False (.amountQuarterCents (filingFine false x))],
    [clause active listed (.componentQuarterCents (400*50000))],
    [clause (active ∧ listed) False (.componentQuarterCents (filingFineGross false x))],
    [clause (active ∧ listed) False (.componentQuarterCents (400*200000))],
    [clause (active ∧ listed) x.intentional (.componentQuarterCents (2*x.preFilingGrossCents))],
    [clause (active ∧ listed ∧ x.intentional) False (.componentQuarterCents (percentageOfFees x))],
    [clause active False (.authority "Apply Commissioner discretion, judicial bar and record duties of 6707A(d)."),
     clause active False (.componentQuarterCents (filingFineGross false x - filingFine false x))],
    [clause True False (.standardMet (reportableDeal false x.facts.deal)),
     clause True False (.standardMet (listed))]]⟩
  | .adviserFailureFTB x =>
    let active := filingFineApplies true x
    ⟨"19182",[
    [clause (mustSend8918 true x.facts ∧ (x.overdueOrLate ∨ x.falseOrIncomplete)) (x.establishes19182cNoticeException ∨ x.prior8264StillSufficientForState) (.amountQuarterCents (filingFine true x))],
    [clause active False (.authority "Exclude Article 3 deficiency procedures.")],
    [clause x.establishes19182cNoticeException False (.authority "No sanction for additional information outside the earlier FTB notice. Verify statutory cross-reference to 18628(d)(2).")],
    [clause active False (.authority "Apply section 19173(e) Chief Counsel discretion and finality."),
     clause active False (.componentQuarterCents (filingFineGross true x - filingFine true x))]]⟩

def overdueAdviser (intent exceptionClaim : Bool) : AdviserFailure :=
  ⟨stateRecipientAdviser 40000000,false,true,false,intent,40000000,exceptionClaim,noRescission⟩

theorem intent_and_prior_notice :
  filingFine false (overdueAdviser false false)=400*200000 ∧
  filingFine false (overdueAdviser true true)=400*300000 ∧
  filingFine true (overdueAdviser true true)=0 := by decide +kernel


abbrev AdviserPenaltyOutcome := Judgments DisclosureSanction
abbrev adviserSanctionRule := readPlan filingFailurePlan

theorem adviserSanction_cases (k : String) (x : AdviserPenalty) (v : AdviserPenaltyOutcome) :
    resolve (adviserSanctionRule k) x=some v ↔ permits (adviserSanctionRule k) x v :=
  prescribed_effect (adviserSanctionRule k) x v
end TaxLaw.HouseholdCreditsLaw
