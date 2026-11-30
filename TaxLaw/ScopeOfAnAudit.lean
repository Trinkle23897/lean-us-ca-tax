import TaxLaw.ReadingEveryParagraph
import TaxLaw.CollectingAnImputedUnderpayment
import TaxLaw.TaxProcedureDecisions
namespace TaxLaw.HouseholdCreditsLaw
open TaxLaw.CodeConstructionLaw (Norm clause Judgment judge three_judgments Plan sentence Judgments decidePlan coveredRows readPlan right_section_only claimAt decision_at every_effect_iff every_paragraph_answered Interpretation interpretationOf CoversSource every_answer_on_record)
open Lean
open TaxLaw.ReturnsAndCollectionLaw (resolve permits Resolution casesFor resolve_by_cases prescribed_effect)
open California (Date)

inductive NonincomeChapter where
 | ordinary | chapter2 | chapter2A | chapter3 | chapter4
 deriving Repr,ToJson,FromJson,DecidableEq

inductive SpecialEnforcement where
 | unpaidTier | terminationOrJeopardy | criminal | indirectProof | foreign | regulatory
 deriving Repr,ToJson,FromJson,DecidableEq

structure PartnershipCoverage where
   filing : PartnershipFiling
   isPartnershipAmountBearingOnChapter1 : Bool
   partnerShareOfSuchAmount : Bool
   adjusted : Bool
   subchapterPayment : Bool
   principalBusinessOutsideUS : Bool
   lastBankruptcyDayBarringIRS : Option Date
   lastBankruptcyDayBarringPetition : Option Date
   ceasedBeforeEffect : Bool
   nonPartnershipFilingCoveredUnderRegulations : Bool
   otherChapter : NonincomeChapter
   relevantToOtherTax : Bool
   reviewed : Nat
   adjustment : Nat
   special : List SpecialEnforcement
   prescribedExclusion : Bool
   alternativeRulesAdopted : Bool
   cfcPartnerAndUSShareholder : Bool
   pficPartnerAnd1295Elector : Bool
   proRataShareCents : Int
   secretaryChangesLookthrough : Bool
   deriving Repr,ToJson,FromJson

def item6241 (q : PartnershipCoverage) := q.isPartnershipAmountBearingOnChapter1 || q.partnerShareOfSuchAmount
def canUseSpecial (q : PartnershipCoverage) := item6241 q && !q.special.isEmpty
def withholdingTransfer (q : PartnershipCoverage) :=
 q.adjusted && item6241 q && q.relevantToOtherTax && (q.otherChapter == .chapter3 || q.otherChapter == .chapter4)
def foreignOwners (q : PartnershipCoverage) :=
  (q.cfcPartnerAndUSShareholder || q.pficPartnerAnd1295Elector) && !q.secretaryChangesLookthrough

inductive Incidentals where
 | otherAuditRules (q : PartnershipCoverage)
 deriving Repr,ToJson,FromJson

def partnershipScopePlan : Incidentals → Plan AuditOutcome
 | .otherAuditRules q =>
   let relevant := item6241 q
   let adjusted := q.adjusted && relevant
   let transferred := withholdingTransfer q
   let stay := q.lastBankruptcyDayBarringIRS.filter (·.valid)
   let filingStay := q.lastBankruptcyDayBarringPetition.filter (·.valid)
   let special := canUseSpecial q
   let ordinary := q.otherChapter == .ordinary
   ⟨"US:6241",[
    [clause True False (.instruct "Use these definitions in chapter 63 subchapter C.")],
    [clause True False (.check (returns6031 q.filing))],
    [clause True False (.check (adjusted))],
    [clause True False (.check (relevant))],
    [clause True False (.check (q.isPartnershipAmountBearingOnChapter1))],
    [clause True False (.check (q.partnerShareOfSuchAmount))],
    [clause True False (.deadline (nominalPartnerDue {q.filing with authorizedDue:=none} 3))],
    [clause q.subchapterPayment False (.cents 0)],
    [clause q.principalBusinessOutsideUS False (.instruct "Treat principal place as District of Columbia for 6234.")],
    [clause stay.isSome False (.instruct "Suspend the prohibited activity's limitation period during the title 11 prohibition and statutory tail.")],
    [clause stay.isSome False (.deadline (stay.map afterSixty))],
    [clause stay.isSome False (.deadline (stay.map (fun d => Procedure.months d 6)))],
    [clause stay.isSome False (.instruct "Apply a rule similar to 6213(f)(2) for 6232(b).")],
    [clause filingStay.isSome False (.deadline (filingStay.map afterSixty))],
    [clause (adjusted ∧ q.ceasedBeforeEffect) False (.instruct "Former partners account for adjustment under regulations.")],
    [clause q.nonPartnershipFilingCoveredUnderRegulations False (.instruct "Extend subchapter to filer, items and interest holders for the year to the prescribed extent.")],
    [clause (¬ordinary) False (.instruct "Subchapter does not govern these chapter 2, 2A, 3 or 4 taxes."),
     clause (¬ordinary ∧ adjusted ∧ q.relevantToOtherTax) False (.instruct "Take relevant chapter 1 adjustment into account.")],
    [clause True False (.check (transferred))],
    [clause transferred False (.year q.reviewed)],
    [clause transferred False (.year q.adjustment)],
    [clause (q.otherChapter = .chapter2 ∨ q.otherChapter = .chapter2A) False (.instruct "Use section 6501(c)(12) assessment limitation.")],
    [clause True False (.instruct "Treasury may require electronic submission notwithstanding 6011(e).")],
    [clause special False (.instruct "Treasury may issue rules for special enforcement matters.")],
    [clause (special ∧ q.prescribedExclusion) False (.instruct "Exclude these items from ordinary procedures to the specified extent.")],
    [clause (special ∧ q.alternativeRulesAdopted) False (.instruct "Apply the prescribed special rules, including assessment and collection.")],
    [clause True False (.check (special))],
    [clause True False (.check (q.special.contains .unpaidTier))],
    [clause True False (.check (q.special.contains .terminationOrJeopardy))],
    [clause True False (.check (q.special.contains .criminal))],
    [clause True False (.check (q.special.contains .indirectProof))],
    [clause True False (.check (q.special.contains .foreign))],
    [clause True False (.check (q.special.contains .regulatory))],
    [clause (foreignOwners q ∧ q.cfcPartnerAndUSShareholder) False (.instruct "Treat US shareholder as partner under rules similar to 951(a)(2)."),
     clause (foreignOwners q ∧ q.cfcPartnerAndUSShareholder) False (.cents q.proRataShareCents)],
    [clause (foreignOwners q ∧ q.pficPartnerAnd1295Elector) False (.instruct "Treat QEF elector equivalently under 1293(b)."),
     clause (foreignOwners q ∧ q.pficPartnerAnd1295Elector) False (.cents q.proRataShareCents)],
    [clause True False (.instruct "Treasury must implement look-through including similar situations.")]]⟩

def foreignTier : PartnershipCoverage :=
  ⟨nonregisteredSourceLLC false,false,true,true,true,true,some ⟨2026,11,30⟩,none,
    false,false,.chapter3,true,2025,2027,[.foreign],false,false,true,false,560000,false⟩

theorem withhold_after_determination :
  withholdingTransfer foreignTier ∧ foreignTier.reviewed<foreignTier.adjustment ∧
    ¬withholdingTransfer {foreignTier with otherChapter:= .chapter2A} := by decide +kernel


abbrev IncidentalsOutcome := Judgments AuditOutcome
abbrev incidentsAuditRule := readPlan partnershipScopePlan

theorem incidentsAudit_cases (k : String) (x : Incidentals) (v : IncidentalsOutcome) :
    resolve (incidentsAuditRule k) x=some v ↔ permits (incidentsAuditRule k) x v :=
  prescribed_effect (incidentsAuditRule k) x v
end TaxLaw.HouseholdCreditsLaw
