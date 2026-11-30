import TaxLaw.ReadingEveryParagraph
import TaxLaw.ClockOnWrittenRequest
import TaxLaw.AdviserLists
import TaxLaw.TaxProcedureDecisions
namespace TaxLaw.HouseholdCreditsLaw
open TaxLaw.CodeConstructionLaw (Norm clause Judgment judge three_judgments Plan sentence Judgments decidePlan coveredRows readPlan right_section_only claimAt decision_at every_effect_iff every_paragraph_answered Interpretation interpretationOf CoversSource every_answer_on_record)
open Lean
open TaxLaw.ReturnsAndCollectionLaw (resolve permits Resolution casesFor resolve_by_cases prescribed_effect)
structure ListFailure where
  facts : AdviserFacts
  clock : RequestClock
  failedAutomaticListedRequirements18648d : Bool
  showsAdditionalRequirementsLackedPriorNotice : Bool
  grossFeesFromActivityCents : Nat
  withinEightYearsForDailyAssessment : Bool
  relief : Rescission
  deriving Repr,ToJson,FromJson

def dailyAuthorized (ca : Bool) (x : ListFailure) :=
  mustKeepList ca x.facts && x.clock.writtenRequest.isSome &&
   (!ca || (x.withinEightYearsForDailyAssessment && !x.showsAdditionalRequirementsLackedPriorNotice))

def dailyFine (ca : Bool) (x : ListFailure) : Option Nat :=
  if dailyAuthorized ca x then (countOnRequest x.clock).map (fun v => 400*10000*v.charged)
  else some 0

def missedAutomatic (x : ListFailure) :=
  mustKeepList true x.facts && listedDeal true x.facts.deal && x.failedAutomaticListedRequirements18648d

def additionalListFine (x : ListFailure) :=
  if missedAutomatic x && !x.showsAdditionalRequirementsLackedPriorNotice then
    max (400*100000) (2*x.grossFeesFromActivityCents)
  else 0

inductive ListPenalty where
 | lateListIRS (x : ListFailure)
 | lateListFTB (x : ListFailure)
 deriving Repr,ToJson,FromJson

def totalListFine (x : ListFailure) : Option Nat := do
  let daily ← dailyFine true x
  let assessed := daily + additionalListFine x
  some (assessed - rescindedAmount true (listedDeal true x.facts.deal) x.relief assessed)

def lateListPlan : ListPenalty → Plan DisclosureSanction
 | .lateListIRS x =>
    let count := countOnRequest x.clock
    let daily := dailyFine false x
    let amount := daily.getD 0
    ⟨"US:6708",[
    [clause daily.isNone False .needDate,
     clause (amount>0) False (.amountQuarterCents amount)],
    [clause (dailyAuthorized false x ∧ count.isSome) False (.counts ((count.map DaysPending.charged).getD 0) ((count.map DaysPending.excused).getD 0))],
    [clause (amount>0) False (.authority "Daily penalty is cumulative.")]]⟩
 | .lateListFTB x =>
    let duty := mustKeepList true x.facts
    let reportable := reportableDeal true x.facts.deal
    let listed := listedDeal true x.facts.deal
    let daily := dailyFine true x
    let total := totalListFine x
    let r := x.relief
    let eligible := daily.isSome && daily.getD 0 > 0 && discretionAllowed true listed r
    let added := additionalListFine x
    let removed := daily.getD 0 + added - total.getD 0
    ⟨"19173",[
    [clause daily.isNone False .needDate,
     clause (daily.isSome ∧ duty) x.showsAdditionalRequirementsLackedPriorNotice (.componentQuarterCents (daily.getD 0))],
    [clause (missedAutomatic x) x.showsAdditionalRequirementsLackedPriorNotice (.componentQuarterCents added)],
    [clause (added>0) False (.componentQuarterCents (400*100000))],
    [clause (added>0) False (.componentQuarterCents (2*x.grossFeesFromActivityCents))],
    [clause x.showsAdditionalRequirementsLackedPriorNotice False (.amountQuarterCents 0)],
    [clause duty False (.monthsOrYears 8),
     clause duty False (.standardMet x.withinEightYearsForDailyAssessment)],
    [clause eligible False (.authority "FTB Chief Counsel alone may rescind all or part."),
     clause eligible False (.componentQuarterCents removed)],
    [clause True False (.standardMet (reportable && !listed))],
    [clause True False (.standardMet (r.historyOfCompliance))],
    [clause True False (.standardMet (r.unintentionalMistakeOfFactShown))],
    [clause True False (.standardMet (r.inequitable))],
    [clause True False (.standardMet (r.promotesComplianceAndAdministration))],
    [clause True False (.authority "Sole discretion of Chief Counsel. No delegation.")],
    [clause True False (.authority "Rescission decision is final in administrative and judicial proceedings.")],
    [clause (daily.getD 0>0) False (.authority "Exclude Article 3 deficiency procedures from the daily assessment and collection.")],
    [clause (total.isSome ∧ duty) False (.amountQuarterCents (total.getD 0)),
     clause (total.getD 0>0) False (.authority "Cumulative with penalties under Parts 10, 11 and 10.2.")]]⟩

def missingList (automatic : Bool) : ListFailure :=
  ⟨stateRecipientAdviser 25000000,if automatic then ⟨none,none,[],[]⟩ else augustDemand,
    automatic,false,25000000,true,noRescission⟩

theorem request_and_automatic_are_distinct :
   dailyFine false (missingList false)=some (400*20000) ∧
   dailyFine false (missingList true)=some 0 ∧
   totalListFine (missingList true)=some (400*125000) := by decide +kernel


abbrev ListPenaltyOutcome := Judgments DisclosureSanction
abbrev lateAdviseeListRule := readPlan lateListPlan

theorem lateAdviseeList_cases (k : String) (x : ListPenalty) (v : ListPenaltyOutcome) :
    resolve (lateAdviseeListRule k) x=some v ↔ permits (lateAdviseeListRule k) x v :=
  prescribed_effect (lateAdviseeListRule k) x v
end TaxLaw.HouseholdCreditsLaw
