import TaxLaw.ReadingEveryParagraph
import TaxLaw.CaliforniaProcedureScope
import TaxLaw.Redetermination
import TaxLaw.TaxProcedureDecisions
namespace TaxLaw.HouseholdCreditsLaw
open TaxLaw.CodeConstructionLaw (Norm clause Judgment judge three_judgments Plan sentence Judgments decidePlan coveredRows readPlan right_section_only claimAt decision_at every_effect_iff every_paragraph_answered Interpretation interpretationOf CoversSource every_answer_on_record)
open Lean
open TaxLaw.ReturnsAndCollectionLaw (resolve permits Resolution casesFor resolve_by_cases prescribed_effect)
open California (Date)

-- Official designations and substantial similarity are findings of fact.
structure Designation where
  federal6011ReportForPotentialAvoidance : Bool
  sameOrSubstantiallySimilarToFederalListing : Bool
  ftbReportableType : Bool
  sameOrSubstantiallySimilarToFTBListing : Bool
  deriving Repr,ToJson,FromJson

def listedDeal (ca : Bool) (d : Designation) :=
  (d.federal6011ReportForPotentialAvoidance && d.sameOrSubstantiallySimilarToFederalListing) ||
    (ca && (d.sameOrSubstantiallySimilarToFTBListing || d.sameOrSubstantiallySimilarToFederalListing))

def reportableDeal (ca : Bool) (d : Designation) :=
  d.federal6011ReportForPotentialAvoidance || (ca && (d.ftbReportableType || listedDeal ca d))

theorem listed_implies_reportable (ca : Bool) (d : Designation) :
  listedDeal ca d → reportableDeal ca d := by
  cases ca <;> simp [listedDeal,reportableDeal] <;> grind

structure StateContacts where
  organized : Bool
  doesBusiness : Bool
  sourceIncome : Bool
  deriving Repr,ToJson,FromJson

def hasContacts (x : StateContacts) := x.organized || x.doesBusiness || x.sourceIncome

-- Direct and indirect gross fees received or expected for ONE transaction.
-- Look through partnerships, S corporations and trusts for the shares.
structure AdviserFacts where
  deal : Designation
  materialAidWithinRegulations : Bool
  adviceOnlyAfterAllReturns : Bool
  additionalBenefitsOnAmendmentExpected : Bool
  beneficiaryEnteredTransaction : Bool
  assistanceFeesCents : Nat
  individualBenefits : Nat
  otherBenefits : Nat
  substantiallyAllFactsOverride : Option Bool
  specialThresholdCents : Option Nat
  ownCA : StateContacts
  aidedTaxpayerCA : StateContacts
  exemptFromReturn : Bool
  designatedOtherActuallyFiled : Bool
  designatedOtherMaintainsSameList : Bool
  deriving Repr,ToJson,FromJson

def substantiallyIndividuals (x : AdviserFacts) : Bool :=
  x.substantiallyAllFactsOverride.getD
     (x.individualBenefits > 0 && 10*x.individualBenefits ≥ 7*(x.otherBenefits+x.individualBenefits))

def nominalAdviserFee (x : AdviserFacts) : Nat :=
  if substantiallyIndividuals x then 5000000 else 25000000

def thresholdForDeal (ca : Bool) (x : AdviserFacts) : Nat :=
  x.specialThresholdCents.getD
    (if listedDeal ca x.deal then
       if substantiallyIndividuals x then 1000000 else 2500000
     else nominalAdviserFee x)

def qualifyingAid (x : AdviserFacts) :=
  x.materialAidWithinRegulations && (!x.adviceOnlyAfterAllReturns || x.additionalBenefitsOnAmendmentExpected)

def materialAdviser (ca : Bool) (x : AdviserFacts) :=
  reportableDeal ca x.deal && qualifyingAid x && x.beneficiaryEnteredTransaction &&
    x.assistanceFeesCents > thresholdForDeal ca x

def adviserNexus (x : AdviserFacts) :=
  hasContacts x.ownCA || (qualifyingAid x && hasContacts x.aidedTaxpayerCA)
def boundAdviser (ca : Bool) (x : AdviserFacts) := materialAdviser ca x && (!ca || adviserNexus x)
def otherReturns (x : AdviserFacts) := x.exemptFromReturn || x.designatedOtherActuallyFiled
def mustSend8918 (ca : Bool) (x : AdviserFacts) := boundAdviser ca x && !otherReturns x
def mustKeepList (ca : Bool) (x : AdviserFacts) :=
  boundAdviser ca x && !x.designatedOtherMaintainsSameList

theorem fee_must_exceed (x : AdviserFacts) (ca : Bool)
    (h : x.assistanceFeesCents ≤ thresholdForDeal ca x) :
    materialAdviser ca x=false := by simp [materialAdviser,h]

theorem exempt_still_keeps (x : AdviserFacts) (ca : Bool) :
    mustKeepList ca {x with exemptFromReturn := true}=mustKeepList ca x := rfl

-- Recognition is the last qualifying event. Nominal dates before relief.
structure AdviserDates where
  recognitionOrChange : Date
  entered : Date
  usListing : Option Date
  ftbIdentification : Option Date
  deriving Repr,ToJson,FromJson

def quarter8918 (d : Date) := Procedure.monthEndAfter {d with month := 3*d.quarter, day := 1} 1
def laterListing (d e : Date) := if d.stamp < e.stamp then e else d
def afterSixty := California.Statute.plusDays 60
def act115 : Date := ⟨2005,10,7⟩

def elapsedSixty (d e : Date) (isReturn : Bool) :=
  let later := laterListing d e
  afterSixty (if isReturn then laterListing later act115 else later)

def federalClock (x : AdviserFacts) (a : AdviserDates) :=
  a.entered.valid && a.entered.stamp ≥ 20000228 && listedDeal false x.deal
def ftbClock (x : AdviserFacts) (a : AdviserDates) :=
  a.entered.valid && a.entered.stamp ≥ 20030902 && x.deal.sameOrSubstantiallySimilarToFTBListing

def dueAfterListing (entered : Date) (onDay : Option Date) (isReturn : Bool) : Option Date :=
  onDay.bind fun d => if entered.valid && d.valid then some (elapsedSixty entered d isReturn) else none

def stateRecipientAdviser (cents : Nat) : AdviserFacts :=
 ⟨⟨true,true,false,false⟩,true,false,false,true,cents,70,30,none,none,
    ⟨false,false,false⟩,⟨false,false,true⟩,false,false,false⟩

def julyListing : AdviserDates := ⟨⟨2025,7,3⟩,⟨2025,5,20⟩,some ⟨2025,7,3⟩,none⟩

theorem fee_at_and_above :
  !mustSend8918 true (stateRecipientAdviser 1000000) &&
   mustSend8918 true (stateRecipientAdviser 1000001) &&
   mustSend8918 false (stateRecipientAdviser 1000001) := by decide +kernel

theorem us_and_ca_nominal :
  quarter8918 julyListing.recognitionOrChange=⟨2025,10,31⟩ ∧
  dueAfterListing julyListing.entered julyListing.usListing true=some ⟨2025,9,1⟩ := by decide +kernel
end TaxLaw.HouseholdCreditsLaw
