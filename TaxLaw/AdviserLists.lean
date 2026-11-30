import TaxLaw.ReadingEveryParagraph
import TaxLaw.AdviserReturns
import TaxLaw.TaxProcedureDecisions
namespace TaxLaw.HouseholdCreditsLaw
open TaxLaw.CodeConstructionLaw (Norm clause Judgment judge three_judgments Plan sentence Judgments decidePlan coveredRows readPlan right_section_only claimAt decision_at every_effect_iff every_paragraph_answered Interpretation interpretationOf CoversSource every_answer_on_record)
open Lean
open TaxLaw.ReturnsAndCollectionLaw (resolve permits Resolution casesFor resolve_by_cases prescribed_effect)
open California (Date)

inductive ListDuty where
  | listIRS (x : AdviserFacts) (preJobsActDuty writtenRequest : Bool) (regulationYears : Option Nat)
  | listFTB (x : AdviserFacts) (a : AdviserDates) (holidays : List Date)
      (writtenRequest : Bool) (regulationYears : Option Nat)
  deriving Repr,ToJson,FromJson

def listPlan : ListDuty → Plan DisclosureFinding
  | .listIRS x old requested years =>
    let needed := mustKeepList false x
    let keep := needed || old
    ⟨"US:6112",[
    [clause (boundAdviser false x) x.designatedOtherMaintainsSameList (.instruct "Maintain an advisee list in the prescribed form.")],
    [clause needed False (.instruct "Identify every person advised subject to the applicable regulations.")],
    [clause needed False (.instruct "Include additional information required by Treasury regulations.")],
    [clause True False (.condition keep)],
    [clause (keep ∧ requested) False .provideList],
    [clause keep False (.keepForYears (years.getD 7))],
    [clause True False (.instruct "Regulations may allocate maintenance of the same list or portion to one of several advisers."),
     clause (boundAdviser false x) False (.condition x.designatedOtherMaintainsSameList)]]⟩
  | .listFTB x a holidays requested years =>
    let needed := mustKeepList true x
    ⟨"18648",[
    [clause needed False (.instruct "Apply 6112 advisee identification, prescribed data and retention."),
     clause needed False (.keepForYears (years.getD 7)),
     clause (needed ∧ requested) False .provideList],
    [clause True False (.instruct "Both Treasury and FTB administer these list rules.")],
    [clause True False (.condition needed)],
    [clause True False (.condition x.ownCA.organized)],
    [clause True False (.condition x.ownCA.doesBusiness)],
    [clause True False (.condition x.ownCA.sourceIncome)],
    [clause True False (.condition (qualifyingAid x && hasContacts x.aidedTaxpayerCA))],
    [clause True False (.condition x.aidedTaxpayerCA.organized)],
    [clause True False (.condition x.aidedTaxpayerCA.doesBusiness)],
    [clause True False (.condition x.aidedTaxpayerCA.sourceIncome)],
    [clause (needed ∧ listedDeal true x.deal) False (.instruct "Follow FTB form and manner in addition to section 6112.")],
    [clause True False (.instruct "FTB requirements are outside Government Code chapter 3.5.")],
    [clause (needed ∧ federalClock x a) False (.deadline (dueAfterListing a.entered a.usListing false) (finalDue (dueAfterListing a.entered a.usListing false) holidays))],
    [clause (needed ∧ federalClock x a) False (.candidate (some (afterSixty a.entered)))],
    [clause (needed ∧ federalClock x a) False (.candidate ((a.usListing.filter (·.valid)).map afterSixty))],
    [clause (needed ∧ ftbClock x a) False (.deadline (dueAfterListing a.entered a.ftbIdentification false) (finalDue (dueAfterListing a.entered a.ftbIdentification false) holidays))],
    [clause (needed ∧ ftbClock x a) False (.candidate (some (afterSixty a.entered)))],
    [clause (needed ∧ ftbClock x a) False (.candidate ((a.ftbIdentification.filter (·.valid)).map afterSixty))]]⟩

def returnsOnlyRelief := {stateRecipientAdviser 1100000 with exemptFromReturn := true}

theorem still_furnish :
  ¬mustSend8918 true returnsOnlyRelief ∧ mustKeepList true returnsOnlyRelief := by decide +kernel

theorem two_early_clocks :
  elapsedSixty ⟨2002,1,1⟩ ⟨2003,6,2⟩ false = ⟨2003,8,1⟩ ∧
  elapsedSixty ⟨2002,1,1⟩ ⟨2003,6,2⟩ true = ⟨2005,12,6⟩ := by decide +kernel


abbrev ListDutyOutcome := Judgments DisclosureFinding
abbrev listDisclosureRule := readPlan listPlan

theorem listDisclosure_cases (k : String) (x : ListDuty) (v : ListDutyOutcome) :
    resolve (listDisclosureRule k) x=some v ↔ permits (listDisclosureRule k) x v :=
  prescribed_effect (listDisclosureRule k) x v
end TaxLaw.HouseholdCreditsLaw
