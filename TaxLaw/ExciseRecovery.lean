import TaxLaw.DeficiencyAction
import TaxLaw.CorrectionPeriods
namespace TaxLaw.LiteralLaw
open Lean
-- One taxable act or omission. Questions refer to *other*
-- taxes for the same act (including both tiers of one section).
open CharityDuty (Event hasSecond)
def joinedSections := [4941,4942,4943,4944,4945,4951,4952,4955,4958,4971,4975]
theorem which_events (e : Event) :
    hasSecond e ↔ CharityDuty.sectionNo e ∈ joinedSections := by cases e <;> decide +kernel
structure AnotherQuestion where
  sectionNumber : Nat
  topic : Nat
  otherTaxSameAct : Bool
  otherRefundSuitMaintained : Bool
  deficiencyPetitionFiledWithTaxCourt : Bool
  omittedByParties : Bool
  deriving Repr,ToJson,FromJson
def mustJoin (e : Event) (q : AnotherQuestion) :=
  hasSecond e && joinedSections.contains q.sectionNumber && q.otherTaxSameAct
def blocks (e : Event) (q : AnotherQuestion) :=
  mustJoin e q && (q.otherRefundSuitMaintained || q.deficiencyPetitionFiledWithTaxCourt)
structure ExciseAction where
  event : Event
  suitConcernsSecondTier : Bool
  firstTierFullyPaidForEvent : Bool
  suitMaintained : Bool
  otherQuestions : List AnotherQuestion
  deriving ToJson,FromJson,Repr
structure EventResult where
  firstTierPaymentSuffices : Bool
  otherSuitOrPetitionBarsThis : Bool
  issuesDeterminedByMaintainedSuit : List Nat
  questionsBarredByOmission : List Nat
  deriving ToJson,DecidableEq,Repr
def questions (e : ExciseAction) (omittedOnly : Bool) :=
  ((e.otherQuestions.filter fun q => e.suitMaintained && mustJoin e.event q &&
    (!omittedOnly || q.omittedByParties)).map AnotherQuestion.topic)
def eventResult (x : ExciseAction) : EventResult :=
  ⟨x.suitConcernsSecondTier && hasSecond x.event && x.firstTierFullyPaidForEvent,
    x.otherQuestions.any (blocks x.event),questions x false,questions x true⟩
theorem all_questions (x : ExciseAction) (omitted : Bool) (i : Nat) :
    i ∈ questions x omitted ↔ ∃ q ∈ x.otherQuestions,
     x.suitMaintained ∧ CharityDuty.sectionNo x.event ∈ joinedSections ∧
     q.sectionNumber ∈ joinedSections ∧ q.otherTaxSameAct ∧ (omitted → q.omittedByParties) ∧ q.topic = i := by
  cases omitted <;> simp [questions,mustJoin,which_events,and_assoc]
def EventTerms (x : ExciseAction) (v : EventResult) :=
  (v.firstTierPaymentSuffices ↔ x.suitConcernsSecondTier ∧ CharityDuty.sectionNo x.event ∈ joinedSections ∧
             x.firstTierFullyPaidForEvent) ∧
  (v.otherSuitOrPetitionBarsThis ↔ ∃ q ∈ x.otherQuestions, mustJoin x.event q ∧
     (q.otherRefundSuitMaintained ∨ q.deficiencyPetitionFiledWithTaxCourt)) ∧
  v.issuesDeterminedByMaintainedSuit = questions x false ∧ v.questionsBarredByOmission = questions x true
theorem excise_terms (x : ExciseAction) (v : EventResult) :
    eventResult x = v ↔ EventTerms x v := by
  have all : EventTerms x (eventResult x) := by simp [EventTerms,eventResult,which_events,blocks,and_assoc]
  constructor
  · rintro rfl; exact all
  · intro other
    cases k : eventResult x;cases v;simp only [EventTerms] at *;grind
end TaxLaw.LiteralLaw
