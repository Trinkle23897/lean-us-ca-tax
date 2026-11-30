import TaxLaw.ReadingEveryParagraph
import TaxLaw.PartnersInAnAnnualElection
import TaxLaw.TaxProcedureDecisions
namespace TaxLaw.HouseholdCreditsLaw
open TaxLaw.CodeConstructionLaw (Norm clause Judgment judge three_judgments Plan sentence Judgments decidePlan coveredRows readPlan right_section_only claimAt decision_at every_effect_iff every_paragraph_answered Interpretation interpretationOf CoversSource every_answer_on_record)
open Lean
open TaxLaw.ReturnsAndCollectionLaw (resolve permits Resolution casesFor resolve_by_cases prescribed_effect)
inductive PartnershipAction where
 | centralized (election : AuditElection) (relatedItem separateRule : Bool)
 | partnerK1 (election : AuditElection) (facts : K1Evidence) (underpaymentFromConflict : Nat)
     (finalDecision partnershipParty : Bool)
 | soleVoice (election : AuditElection) (designated substantialPresence secretaryAppointed action finalDecision : Bool)
 deriving Repr,ToJson,FromJson

def annualRegime : PartnershipAction → Plan BbaEffect
 | .centralized q related separateRule =>
   let elected := optedOut q
   ⟨"US:6221",[
    [clause related (elected ∨ separateRule) (.required "Determine adjustments and applicability of penalties, additions and additional amounts at partnership level. Assess and collect resulting tax there.")],
    [clause elected False .electOut],
    [clause True False (.status (q.elected))],
    [clause True False (.count (electionSize q)),
     clause True False (.status (decide (electionSize q≤100)))],
    [clause True False (.status (q.partners.all eligibleOwner))],
    [clause True False (.status (q.timelyReturn && q.allNamesAndRequiredOrPermittedAlternativeIds))],
    [clause True False (.status (q.timelyReturn))],
    [clause True False (.status (q.allNamesAndRequiredOrPermittedAlternativeIds))],
    [clause True False (.status (q.allNotifiedAsPrescribed))],
    [clause True False (.count (ownerStatements q))],
    [clause (ownerStatements q>0) False (.required "Disclose names and TINs for required S corporation shareholder statements.")],
    [clause True False (.count (electionSize q))],
    [clause True False (.permitted "Treasury may allow alternative identification for foreign partners.")],
    [clause True False (.permitted "Treasury may prescribe look-through rules for other types.")]]⟩
 | .partnerK1 e s amount finalRuling partnershipInCase =>
   let applies := related6222 e s
   let exception := mayDiffer s
   let imposed := applyMath6222 e s amount
   ⟨"US:6222",[
    [clause applies exception (.required "Treat each item consistently with the partnership return.")],
    [clause imposed False (.arithmeticAssessment amount),
     clause imposed False (.required "Apply mathematical or clerical error procedures except 6213(b)(2).")],
    [clause True False (.status (applies && exception))],
    [clause True False (.status (s.corporateReturnFiled && s.treatmentPossiblyDiffers))],
    [clause True False (.status (!s.corporateReturnFiled))],
    [clause True False (.status (s.statementIdentifyingDifference))],
    [clause (applies ∧ exception) False (.permitted "Disclosed inconsistency takes item outside subsections (a) and (b).")],
    [clause True False (.status (scheduleReliance s))],
    [clause True False (.status (s.agencySatisfiedConsistentWithOwnerSchedule))],
    [clause True False (.status (s.electedScheduleReliance))],
    [clause (applies ∧ exception ∧ finalRuling) partnershipInCase .doesNotBindPartnership],
    [clause (applies ∧ ¬exception ∧ s.negligenceOrDisregard) False (.required "Determine any addition under chapter 68, subchapter A, part II.")]]⟩
 | .soleVoice e designated present appointed action judgment =>
   let applies := !optedOut e
   ⟨"US:6223",[
    [clause applies False (.representative (representative designated present appointed)),
     clause applies False (.required "Designate a partner or other person with substantial US presence as the sole representative.")],
    [clause (applies ∧ (action ∨ judgment)) False .bindsPartnershipAndPartners],
    [clause (applies ∧ action) False .bindsPartnershipAndPartners],
    [clause (applies ∧ judgment) False .bindsPartnershipAndPartners]]⟩

def k1Discrepancy (disclose : Bool) := (sExample disclose).k1
theorem independent_representative :
   representative true false true = .selectedByService ∧
   representative true true false = .partnershipDesignated := by decide +kernel


abbrev PartnershipActionOutcome := Judgments BbaEffect
abbrev auditElectionRule := readPlan annualRegime

theorem auditElection_cases (k : String) (x : PartnershipAction) (v : PartnershipActionOutcome) :
    resolve (auditElectionRule k) x=some v ↔ permits (auditElectionRule k) x v :=
  prescribed_effect (auditElectionRule k) x v
end TaxLaw.HouseholdCreditsLaw
