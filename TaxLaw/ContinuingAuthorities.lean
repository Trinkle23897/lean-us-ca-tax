import TaxLaw.ParagraphJudgments
import TaxLaw.RevenueLanguage
import TaxLaw.TaxProcedureDecisions
namespace TaxLaw.CodeConstructionLaw
open Lean
open TaxLaw.ReturnsAndCollectionLaw (resolve permits Resolution casesFor resolve_by_cases prescribed_effect)
open California (Date)

inductive Preliminary where
 | actTitle
 | existingProvision (priorStatute sameSubject substantiallySame : Bool)
 | officeAtCommencement (holdsOffice repealedAct officeContinued : Bool)
 | pendingProceeding (actionOrProceedingCommenced accruedRight feasibleProcedure : Bool)
 | generalProvisions (contraryContext : Bool)
 | codeHeadings (divisionPartChapterArticleOrSection : Bool)
 | deputyMayAct (grantedPowerOrDuty deputy authorized expresslyPersonal : Bool)
 | incorporatedLaw (referenceToPartOfThisOrAnotherLaw : Bool)
 | informality (revenueProceeding informal untimely : Bool)
 | ordinaryMail (requiresNotice expresslyDifferent : Bool)
 | unseveredRemainder (provisionOrApplicationInvalidated : Bool)
 | codeCommencement (originalCodeOrAmendmentAtSession53 : Bool)
 | chooseCounty (authorizedRevenueViolationOrSpecificPerformance otherVenueProvision : Bool)
 | sisterState (validStateOrLocalLiability likeComity : Bool)
 | sueAcrossStates (division part : Nat) (agOrAppropriatePoliticalOfficial
      dueToCaliforniaOrSubdivision sisterStateOfficerCollectingWithComity authorityCertifiedUnderGreatSeal : Bool)
 | certifiedMail (registeredRequired sentRegistered sentCertified : Bool)
 deriving Repr, ToJson, FromJson

inductive ConstructionEffect where
 | namedRevenueAndTaxationCode | restatedAndContinued | retainFormerTenure
 | accruedOrPendingUnaffected | procedureMustConformToExtentPossible
 | followingGeneralProvisionsGovern | headingHasNoInterpretiveEffect
 | delegateMayExerciseOrPerform | amendmentsAndAdditionsNowOrLaterIncluded
 | theseGroundsCannotInvalidate | mayUseCivilProcedureMailService
 | restAndOtherApplicationsUnaffected | starts (day : Date)
 | mayCommenceAndProsecuteInChosenCounty | courtsMustRecognizeAndEnforce
 | outwardSuitAuthorized | inwardSuitAuthorized | authorityConclusivelyEstablished
 | mailMethodSatisfied
 deriving Repr, ToJson, DecidableEq

-- §5 makes the applicable context a separate premise of a reading.
-- A specific frozen incorporation date is resolved before the default in §9.
def preliminary : Preliminary → Plan ConstructionEffect
 | .actTitle => sentence "1" (clause True False .namedRevenueAndTaxationCode)
 | .existingProvision previous same alike =>
    sentence "2" (clause (previous ∧ same ∧ alike) False .restatedAndContinued)
 | .officeAtCommencement holds repealed continues =>
    sentence "3" (clause (holds ∧ repealed ∧ continues) False .retainFormerTenure)
 | .pendingProceeding pending accrued feasible => ⟨"4",[[
    clause (pending ∨ accrued) False .accruedOrPendingUnaffected,
    clause feasible False .procedureMustConformToExtentPossible]]⟩
 | .generalProvisions contrary =>
    sentence "5" (clause True contrary .followingGeneralProvisionsGovern)
 | .codeHeadings listed => sentence "6" (clause listed False .headingHasNoInterpretiveEffect)
 | .deputyMayAct assigned deputy authorized personal =>
    sentence "7" (clause (assigned ∧ (deputy ∨ authorized)) personal .delegateMayExerciseOrPerform)
 | .incorporatedLaw ref => sentence "9"
    (clause ref False .amendmentsAndAdditionsNowOrLaterIncluded)
 | .informality revenue informal late =>
    sentence "24" (clause (revenue ∧ (informal ∨ late)) False .theseGroundsCannotInvalidate)
 | .ordinaryMail must other =>
    sentence "25" (clause must other .mayUseCivilProcedureMailService)
 | .unseveredRemainder invalid =>
    sentence "26" (clause invalid False .restAndOtherApplicationsUnaffected)
 | .codeCommencement code => sentence "27" (clause code False (.starts ⟨1941,2,1⟩))
 | .chooseCounty eligible other =>
    sentence "29" (clause eligible other .mayCommenceAndProsecuteInChosenCounty)
 | .sisterState lawful reciprocal =>
    sentence "30" (clause (lawful ∧ reciprocal) False .courtsMustRecognizeAndEnforce)
 | .sueAcrossStates d p officer lawful other evidence =>
    let excluded := d=2 ∧ (p=8 ∨ p=9)
    ⟨"31",[[clause (officer ∧ lawful) excluded .outwardSuitAuthorized,
            clause other excluded .inwardSuitAuthorized,
            clause evidence excluded .authorityConclusivelyEstablished]]⟩
 | .certifiedMail must registered certified =>
    sentence "36" (clause (must ∧ Construction.registeredIncludes registered certified)
       False .mailMethodSatisfied)

theorem delegation_iff (a d grant personal : Bool) :
    claimAt (decidePlan (preliminary (.deputyMayAct a d grant personal))) 0 0 =
       some (.enacted .delegateMayExerciseOrPerform) ↔
    a ∧ Construction.delegate d grant personal := by
   cases a <;> cases d <;> cases grant <;> cases personal <;> decide

theorem no_action_under_part_exception (p : Nat) (covered : p=8 ∨ p=9) :
   decidePlan (preliminary (.sueAcrossStates 2 p true true true true)) =
   [[.excepted,.excepted,.excepted]] := by
   simp [preliminary,decidePlan,judge,clause,covered]

abbrev PreliminaryOutcome := Judgments ConstructionEffect
abbrev continuityRule := readPlan preliminary

theorem continuity_cases (k : String) (x : Preliminary) (v : PreliminaryOutcome) :
    resolve (continuityRule k) x=some v ↔ permits (continuityRule k) x v :=
  prescribed_effect (continuityRule k) x v
end TaxLaw.CodeConstructionLaw
