import TaxLaw.ContinuingAuthorities
import TaxLaw.TaxProcedureDecisions
namespace TaxLaw.CodeConstructionLaw
open Lean
open TaxLaw.ReturnsAndCollectionLaw (resolve permits Resolution casesFor resolve_by_cases prescribed_effect)
structure Conflict where
  provisionOrApplicationInvalid : Bool
  federalLawOrExecutiveOrderRefersTo1939 : Bool
  correspondingProvisionHere : Bool
  referenceExplicitlyDifferentOrManifestlyIncompatible : Bool
  sameItemSubtitleAAnd1939Chapter1Or2 : Bool
  doubleCountDistinctlyExpressedOrManifestlyIntended : Bool
  treatyAndRevenueLawCompared : Bool
  provisionDisregardingPostAugust161954Amendments : Bool
  contradictsTreatyInEffectAugust161954 : Bool
  determinationOfActualOrPossibleCodeLiability : Bool
  deriving Repr, ToJson, FromJson

structure OldLaw where
  applicationDependsOnOrPrescribedByRegulations : Bool
  inForceImmediatelyBeforeEnactment : Bool
  couldBePrescribedUnderProvision : Bool
  regulationsAlreadyPromulgated : Bool
  refersToOrDependsOnPriorPeriod : Bool
  appropriateAndConsistent : Bool
  electionOrAct1939EffectiveLaterAbsentEnactment : Bool
  currentLawCorresponds : Bool
  deriving Repr, ToJson, FromJson

inductive FederalContinuity where
 | resolvingConflict (facts : Conflict)
 | underOldTitle (facts : OldLaw)
 | federalDepositary (properTreasuryDepositor correctDepositaryOfficer receiptForTheirDeposit : Bool)
 | landRedemption (qualifyingRedemption necessaryExpense : Bool)
     (priorAppropriationsCents : Nat) (soldAfterUnitedStatesRedemption : Bool) (expendedCents : Nat)
 deriving Repr, ToJson, FromJson

inductive ContinuationEffect where
 | remainderAndOtherApplicationsUnaffected | includeCorrespondingTitle26Reference
 | sameItemCannotEnterBothTaxes | neitherPreferredBySourceType
 | oldProvisionInapplicableAgainstProtectedTreaty
 | privacyAct552a_d2through4_and_gDoNotApplyDirectlyOrIndirectly
 | applyOldInstructionsRulesOrRegulationsAsPromulgated
 | referToCorrespondingPriorRevenueLaw | giveEffectUnderCorrespondingProvision
 | secretaryMayChooseOneOrMorePerStateForRevenueSafekeeping
 | sufficientSettlementVoucher
 | secretaryRevolvingFundWithoutFiscalYearLimit | mayFundRedemptionExpense
 | remainingNecessaryAppropriationAuthorityCents (n : Nat)
 | reimburseFromSaleProceedsCents (expense : Nat)
 | maintainAdequateAccountsAndReportAnnually
 deriving Repr, ToJson, DecidableEq

def federalContinuity : FederalContinuity → Plan ContinuationEffect
 | .resolvingConflict q => ⟨"US:7852",[
    [clause q.provisionOrApplicationInvalid False .remainderAndOtherApplicationsUnaffected],
    [clause (q.federalLawOrExecutiveOrderRefersTo1939 ∧ q.correspondingProvisionHere)
      q.referenceExplicitlyDifferentOrManifestlyIncompatible .includeCorrespondingTitle26Reference],
    [clause q.sameItemSubtitleAAnd1939Chapter1Or2 q.doubleCountDistinctlyExpressedOrManifestlyIntended
      .sameItemCannotEnterBothTaxes],
    [clause q.treatyAndRevenueLawCompared False .neitherPreferredBySourceType],
    [clause (q.provisionDisregardingPostAugust161954Amendments ∧ q.contradictsTreatyInEffectAugust161954)
      False .oldProvisionInapplicableAgainstProtectedTreaty],
    [clause q.determinationOfActualOrPossibleCodeLiability False
       .privacyAct552a_d2through4_and_gDoNotApplyDirectlyOrIndirectly]]⟩
 | .underOldTitle q => ⟨"US:7807",[
    [clause (q.applicationDependsOnOrPrescribedByRegulations ∧ q.inForceImmediatelyBeforeEnactment ∧
      q.couldBePrescribedUnderProvision) q.regulationsAlreadyPromulgated
      .applyOldInstructionsRulesOrRegulationsAsPromulgated],
    [clause (q.refersToOrDependsOnPriorPeriod ∧ q.appropriateAndConsistent) False
      .referToCorrespondingPriorRevenueLaw],
    [clause (q.electionOrAct1939EffectiveLaterAbsentEnactment ∧ q.currentLawCorresponds)
      False .giveEffectUnderCorrespondingProvision]]⟩
 | .federalDepositary employee officer deposit => ⟨"US:7808",[[
    clause True False .secretaryMayChooseOneOrMorePerStateForRevenueSafekeeping,
    clause (employee ∧ officer ∧ deposit) False .sufficientSettlementVoucher]]⟩
 | .landRedemption covered needed prior sale amount => ⟨"US:7810",[
    [clause True False .secretaryRevolvingFundWithoutFiscalYearLimit,
     clause (covered ∧ needed) False .mayFundRedemptionExpense,
     clause True False (.remainingNecessaryAppropriationAuthorityCents (1000000000-prior))],
    [clause sale False (.reimburseFromSaleProceedsCents amount)],
    [clause True False .maintainAdequateAccountsAndReportAnnually]]⟩

theorem no_double_count_iff (q : Conflict) :
   claimAt (decidePlan (federalContinuity (.resolvingConflict q))) 2 0 =
      some (.enacted .sameItemCannotEnterBothTaxes) ↔
      q.sameItemSubtitleAAnd1939Chapter1Or2 ∧ ¬q.doubleCountDistinctlyExpressedOrManifestlyIntended := by
  rw [every_effect_iff]
  simp [claimAt,federalContinuity,clause]

theorem two_severability_rules (q : Conflict) :
   claimAt (decidePlan (federalContinuity (.resolvingConflict q))) 0 0 =
     some (.enacted .remainderAndOtherApplicationsUnaffected) ↔
   claimAt (decidePlan (preliminary (.unseveredRemainder q.provisionOrApplicationInvalid))) 0 0 =
     some (.enacted .restAndOtherApplicationsUnaffected) := by
  rw [every_effect_iff,every_effect_iff]
  simp [claimAt,federalContinuity,preliminary,sentence,clause]

def grandfather (oldProvision : Bool) : FederalContinuity :=
   .resolvingConflict ⟨true,true,true,false,true,false,true,oldProvision,true,false⟩

abbrev FederalContinuityOutcome := Judgments ContinuationEffect
abbrev titleTransitionRule := readPlan federalContinuity

theorem titleTransition_cases (k : String) (x : FederalContinuity) (v : FederalContinuityOutcome) :
    resolve (titleTransitionRule k) x=some v ↔ permits (titleTransitionRule k) x v :=
  prescribed_effect (titleTransitionRule k) x v
end TaxLaw.CodeConstructionLaw
