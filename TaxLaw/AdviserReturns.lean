import TaxLaw.ReadingEveryParagraph
import TaxLaw.TransactionDisclosures
import TaxLaw.TaxProcedureDecisions
namespace TaxLaw.HouseholdCreditsLaw
open TaxLaw.CodeConstructionLaw (Norm clause Judgment judge three_judgments Plan sentence Judgments decidePlan coveredRows readPlan right_section_only claimAt decision_at every_effect_iff every_paragraph_answered Interpretation interpretationOf CoversSource every_answer_on_record)
open Lean
open TaxLaw.ReturnsAndCollectionLaw (resolve permits Resolution casesFor resolve_by_cases prescribed_effect)
open California (Date)

inductive DisclosureFinding where
  | instruct (rule : String)
  | condition (satisfied : Bool)
  | feeFloorCents (cents : Nat)
  | submit8918 | copy8918 | equivalentInformation
  | provideList | keepForYears (years : Nat)
  | candidate (nominal : Option Date)
  | deadline (nominal following : Option Date)
  | invalidChronology
  deriving Repr,DecidableEq,ToJson

def finalDue (nominal : Option Date) (closed : List Date) :=
  if closed.all (·.valid) then nominal.bind (fun d => Returns.following d closed) else none

def usual8918Date (a : AdviserDates) : Option Date :=
  if a.recognitionOrChange.valid && a.entered.valid && a.entered.stamp ≤ a.recognitionOrChange.stamp then
     some (quarter8918 a.recognitionOrChange)
  else none

inductive DisclosureDuty where
  | taxpayerReport (d : Designation) (part : DivisionCharge)
      (liable requiredDocument separateRule : Bool)
  | adviserUS (x : AdviserFacts) (a : AdviserDates) (holidays : List Date)
  | adviserCA (x : AdviserFacts) (a : AdviserDates) (holidays : List Date)
      (previous8264SameTransactionSufficient : Bool)
  deriving Repr,ToJson,FromJson

-- Dates in the later-of calculation are kept visible, including the extra
-- AB 115 candidate applicable to returns and absent from the list deadline.
def disclosurePlan : DisclosureDuty → Plan DisclosureFinding
  | .taxpayerReport d kind liable document separate =>
    let applies := liable && kind  !=  .other
    let report := applies && document
    ⟨"18407",[
    [clause applies separate (.instruct "Apply IRC 6011 subject to the state modifications.")],
    [clause applies False (.instruct "Apply the modified general requirements of 6011(a).")],
    [clause True False (.condition applies)],
    [clause applies False (.instruct "Apply Treasury income tax or FTB requirements.")],
    [clause (report ∧ reportableDeal true d) False (.instruct "Report the reportable transaction on the required return or statement.")],
    [clause (report ∧ listedDeal true d) False (.instruct "Report the listed transaction.")],
    [clause (listedDeal true d) False (.instruct "FTB must publish through notices or other positions and post on its website.")],
    [clause True False (.instruct "FTB must conduct public outreach on new and increased penalties.")],
    [clause True False (.instruct "Government Code chapter 3.5 does not govern the FTB listing standards or guidance.")],
    [clause applies False (.instruct "Use section 18408 identification in place of 6011(b).")],
    [clause applies False (.instruct "Exclude 6011(c) DISC and FSC rules.")],
    [clause applies False (.instruct "Exclude 6011(d) section 912 information.")],
    [clause applies False (.instruct "Apply 18408 changes to 6011(e) electronic filing.")],
    [clause applies False (.instruct "Exclude 6011(f)(2) incentives.")]]⟩
  | .adviserUS x a holidays =>
    let needed := mustSend8918 false x
    let due := usual8918Date a
    ⟨"US:6111",[
    [clause (materialAdviser false x) (otherReturns x) .submit8918],
    [clause needed False (.instruct "Identify and describe the transaction.")],
    [clause needed False (.instruct "Describe the anticipated tax benefits.")],
    [clause needed False (.instruct "Include other information prescribed by Treasury.")],
    [clause needed False (.deadline due (finalDue due holidays)),
     clause (needed ∧ due.isNone) False .invalidChronology],
    [clause True False (.condition (reportableDeal false x.deal))],
    [clause True False (.condition (materialAdviser false x))],
    [clause True False (.condition (qualifyingAid x))],
    [clause True False (.feeFloorCents (thresholdForDeal false x)),
     clause True False (.condition (decide (x.assistanceFeesCents > thresholdForDeal false x)))],
    [clause True False (.feeFloorCents (nominalAdviserFee x))],
    [clause (substantiallyIndividuals x) False (.feeFloorCents 5000000)],
    [clause (¬substantiallyIndividuals x) False (.feeFloorCents 25000000)],
    [clause True False (.condition (reportableDeal false x.deal))],
    [clause True False (.instruct "Treasury may issue implementing regulations.")],
    [clause True False (.instruct "Regulations may designate a single required filer among multiple advisers."),
     clause True False (.condition x.designatedOtherActuallyFiled)],
    [clause True False (.instruct "Regulations may exempt returns."),
     clause True False (.condition x.exemptFromReturn)],
    [clause True False (.instruct "Treasury may prescribe other necessary or appropriate rules.")]]⟩
  | .adviserCA x a holidays prior =>
    let needed := mustSend8918 true x && !prior
    let ordinary := needed && !federalClock x a
    let due := usual8918Date a
    ⟨"18628",[
    [clause (boundAdviser true x) (otherReturns x ∨ prior) .submit8918,
     clause (needed ∧ due.isNone) False .invalidChronology],
    [clause (ordinary ∧ mustSend8918 false x) False .copy8918,
     clause (ordinary ∧ ¬mustSend8918 false x) False .equivalentInformation,
     clause (ordinary ∧ ¬ftbClock x a) False (.deadline due (finalDue due holidays))],
    [clause ordinary False (.instruct "Include additional information required by FTB Notice.")],
    [clause True False (.instruct "Additional information is outside Government Code chapter 3.5.")],
    [clause True False (.instruct "Both Treasury and FTB may prescribe requirements under 6111.")],
    [clause True False (.condition (boundAdviser true x))],
    [clause True False (.condition x.ownCA.organized)],
    [clause True False (.condition x.ownCA.doesBusiness)],
    [clause True False (.condition x.ownCA.sourceIncome)],
    [clause True False (.condition (qualifyingAid x && hasContacts x.aidedTaxpayerCA))],
    [clause True False (.condition x.aidedTaxpayerCA.organized)],
    [clause True False (.condition x.aidedTaxpayerCA.doesBusiness)],
    [clause True False (.condition x.aidedTaxpayerCA.sourceIncome)],
    [clause (needed ∧ federalClock x a) False (.deadline (dueAfterListing a.entered a.usListing true) (finalDue (dueAfterListing a.entered a.usListing true) holidays))],
    [clause (needed ∧ federalClock x a) False (.candidate (some (afterSixty a.entered)))],
    [clause (needed ∧ federalClock x a) False (.candidate ((a.usListing.filter (·.valid)).map afterSixty))],
    [clause (needed ∧ federalClock x a) False (.candidate (some (afterSixty act115)))],
    [clause (needed ∧ ftbClock x a) False (.deadline (dueAfterListing a.entered a.ftbIdentification true) (finalDue (dueAfterListing a.entered a.ftbIdentification true) holidays))],
    [clause (needed ∧ ftbClock x a) False (.candidate (some (afterSixty a.entered)))],
    [clause (needed ∧ ftbClock x a) False (.candidate ((a.ftbIdentification.filter (·.valid)).map afterSixty))],
    [clause (needed ∧ ftbClock x a) False (.candidate (some (afterSixty act115)))]]⟩

def listedCADeadline : Option Date :=
  finalDue (dueAfterListing julyListing.entered julyListing.usListing true) [⟨2025,9,1⟩]

theorem when_labor_day_closed : listedCADeadline=some ⟨2025,9,2⟩ := by decide +kernel

def ftbOnly : Designation := ⟨false,false,false,true⟩
theorem state_adds_listing :
  reportableDeal true ftbOnly ∧ ¬reportableDeal false ftbOnly := by decide +kernel


abbrev DisclosureDutyOutcome := Judgments DisclosureFinding
abbrev disclosureDutyRule := readPlan disclosurePlan

theorem disclosureDuty_cases (k : String) (x : DisclosureDuty) (v : DisclosureDutyOutcome) :
    resolve (disclosureDutyRule k) x=some v ↔ permits (disclosureDutyRule k) x v :=
  prescribed_effect (disclosureDutyRule k) x v
end TaxLaw.HouseholdCreditsLaw
