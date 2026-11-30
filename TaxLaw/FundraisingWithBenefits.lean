import TaxLaw.ReadingEveryParagraph
import TaxLaw.QuidProQuoStatements
import TaxLaw.TaxProcedureDecisions
namespace TaxLaw.HouseholdCreditsLaw
open TaxLaw.CodeConstructionLaw (Norm clause Judgment judge three_judgments Plan sentence Judgments decidePlan coveredRows readPlan right_section_only claimAt decision_at every_effect_iff every_paragraph_answered Interpretation interpretationOf CoversSource every_answer_on_record)
open Lean
open TaxLaw.ReturnsAndCollectionLaw (resolve permits Resolution casesFor resolve_by_cases prescribed_effect)
open AnnualTaxLaw (LinkedPayment Disclosure StatementDue statement6115 deficient eventPenalty)

-- Group identical findings within one fundraising event or mailing.
-- Showing federal compliance satisfies the state requirement by itself.
structure BenefitStatement where
  federalComplianceShown : Bool
  evidence : Disclosure
  yearGiven : Nat
  times : Nat
  deriving Repr,ToJson,FromJson

def remainingGifts (xs : List BenefitStatement) :=
  (xs.filter (fun p => p.yearGiven≥1997 && !p.federalComplianceShown)).map fun p => (p.evidence,p.times)

def stateEventPenalty (xs : List BenefitStatement) := eventPenalty (remainingGifts xs)

theorem showing_compliance (p : BenefitStatement) (xs : List BenefitStatement)
    (h : p.federalComplianceShown) : stateEventPenalty (p::xs)=stateEventPenalty xs := by
  simp [stateEventPenalty,remainingGifts,h]

inductive EventDisclosure where
 | benefitStatement (gift : BenefitStatement)
 | missingDonorStatement (events : List (List BenefitStatement))
 deriving Repr,ToJson,FromJson

inductive EventResult where
 | statementRequired (content : Option StatementDue)
 | federalSuffices | datesIncluded
 | dollars (perEvent : List Nat) (total : Nat)
 | federalShowings (count : Nat)
 deriving Repr,DecidableEq,ToJson

def fundraisingPlan : EventDisclosure → Plan EventResult
 | .benefitStatement p =>
    let applicableYear := p.yearGiven≥1997
    let terms := statement6115 p.evidence.payment
    ⟨"18648.5",[
     [clause (applicableYear ∧ terms.isSome) p.federalComplianceShown (.statementRequired terms)],
     [clause (applicableYear ∧ p.federalComplianceShown) False .federalSuffices],
     [clause applicableYear False .datesIncluded]]⟩
 | .missingDonorStatement es =>
    let amounts := es.map stateEventPenalty
    let relevant := es.flatten.filter (fun p => p.yearGiven≥1997)
    let satisfied := ((relevant.filter (·.federalComplianceShown)).map (·.times)).sum
    ⟨"19182.5",[
      [clause (amounts.sum>0) False (.dollars amounts amounts.sum)],
      [clause (satisfied>0) False (.federalShowings satisfied)],
      [clause (!relevant.isEmpty) False .datesIncluded]]⟩

def benefitDinner (proof : Bool) (donors : Nat) : BenefitStatement :=
   ⟨proof,⟨AnnualTaxLaw.dinner 1,false,false,false,false⟩,2025,donors⟩

def twoDinners := [[benefitDinner false 502],[benefitDinner true 90,benefitDinner false 10]]

theorem separate_events :
   twoDinners.map stateEventPenalty=[5000,100] ∧
   stateEventPenalty twoDinners.flatten=5000 := by decide +kernel


abbrev EventDisclosureOutcome := Judgments EventResult
abbrev charityDisclosureRule := readPlan fundraisingPlan

theorem charityDisclosure_cases (k : String) (x : EventDisclosure) (v : EventDisclosureOutcome) :
    resolve (charityDisclosureRule k) x=some v ↔ permits (charityDisclosureRule k) x v :=
  prescribed_effect (charityDisclosureRule k) x v
end TaxLaw.HouseholdCreditsLaw
