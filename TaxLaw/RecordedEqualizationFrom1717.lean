import TaxLaw.SingleRuleBinding
import TaxLaw.JointBoards
import TaxLaw.LastEqualized

namespace TaxLaw.SingleDecisionsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

inductive RecordedEqualizationFrom1717Question where
  | technicalCA1717 («necessaryCommissionStaff» : Bool)
  | authorityCA1718 («inArticle» : Bool)
  | countyChargeCA1719 («commissionCost» : Nat)
  | noDelegationCA1720 («delegatesAppraisal» : Bool) («toPrivate» : Bool)
  | soleRoutesCA1721 («byAssessor» : Bool) («boardAuthorizedIndividual» : Bool) («underThisArticle» : Bool)
  | uniformRulesCA1752_2 («participants» : Bool) («requiredToFacilitateAndUnify» : Bool)
  | defaultArticlesCA1752_3 («start» : Nat) («relevantToFunctions» : Bool) («specificOverride» : Bool)
  | supervisorExclusionCA1753_2 («memberOrAlternate» : Bool) («currentSupervisor» : Bool)
  | superiorWhereCA1753_3 («challengeByAssessorOrAssessee» : Bool) («propertyJudicialCounty» : Nat)
  | accessionCA1755 («current» : Nat) («favorableResolutions» : Nat) («subsequentOrdinance» : Bool)
  | mirrorMethodsCA1816 («state108» : Bool) («sameAsAssessors» : Bool)
  | correctNowCA1841 («properNotice» : Bool) («receivedByAuditor» : Bool) («corrected» : Nat)
  | fullRollCA2051 («all109» : List Nat) («subset» : List Nat)
  | publicPropertyCA2056 («publicOrExempt» : Bool) («required» : Bool) («absent» : Bool) («noOtherMethod» : Bool) («writtenEstimate» : Nat)
  | excludeWaterRightsCA2125 («officialValueAllocation» : Bool) («courtImpoundment» : Bool) («localTotal» : Nat) («disputedValue» : Nat)
  deriving Repr, ToJson, FromJson

def recordedEqualizationFrom1717Plan : RecordedEqualizationFrom1717Question → Plan Finding
  | .technicalCA1717 a0 =>
    let d : SourceReading.Decision (Option (Bool × Bool)) := CountyEqualization.technical.rule.run (SourceReading.Subject.mk (some true) a0)
    ⟨"1717",[[optional d]]⟩
  | .authorityCA1718 a0 =>
    let d : SourceReading.Decision (Option String) := CountyEqualization.authority.rule.run (SourceReading.Subject.mk (some true) a0)
    ⟨"1718",[[optional d]]⟩
  | .countyChargeCA1719 a0 =>
    let d : SourceReading.Decision (String × Nat) := CountyEqualization.countyCharge.rule.run (SourceReading.Subject.mk (some true) a0)
    ⟨"1719",[[computed d]]⟩
  | .noDelegationCA1720 a0 a1 =>
    let d : SourceReading.Decision Bool := CountyEqualization.noDelegation.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"1720",[[predicate d]]⟩
  | .soleRoutesCA1721 a0 a1 a2 =>
    let d : SourceReading.Decision Bool := CountyEqualization.soleRoutes.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2))
    ⟨"1721",[[predicate d]]⟩
  | .uniformRulesCA1752_2 a0 a1 =>
    let d : SourceReading.Decision Bool := CountyEqualization.uniformRules.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"1752.2",[[predicate d]]⟩
  | .defaultArticlesCA1752_3 a0 a1 a2 =>
    let d : SourceReading.Decision Bool := CountyEqualization.defaultArticles.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2))
    ⟨"1752.3",[[predicate d]]⟩
  | .supervisorExclusionCA1753_2 a0 a1 =>
    let d : SourceReading.Decision Bool := CountyEqualization.supervisorExclusion.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"1753.2",[[predicate d]]⟩
  | .superiorWhereCA1753_3 a0 a1 =>
    let d : SourceReading.Decision (Option Nat) := CountyEqualization.superiorWhere.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"1753.3",[[optional d]]⟩
  | .accessionCA1755 a0 a1 a2 =>
    let d : SourceReading.Decision Bool := CountyEqualization.accession.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2))
    ⟨"1755",[[predicate d]]⟩
  | .mirrorMethodsCA1816 a0 a1 =>
    let d : SourceReading.Decision Bool := CountyEqualization.mirrorMethods.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"1816",[[predicate d]]⟩
  | .correctNowCA1841 a0 a1 a2 =>
    let d : SourceReading.Decision (Bool × Option Nat) := CountyEqualization.correctNow.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2))
    ⟨"1841",[[computed d]]⟩
  | .fullRollCA2051 a0 a1 =>
    let d : SourceReading.Decision Bool := CountyEqualization.fullRoll.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"2051",[[predicate d]]⟩
  | .publicPropertyCA2056 a0 a1 a2 a3 a4 =>
    let d : SourceReading.Decision (Option Nat) := CountyEqualization.publicProperty.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2,a3,a4))
    ⟨"2056",[[optional d]]⟩
  | .excludeWaterRightsCA2125 a0 a1 a2 a3 =>
    let d : SourceReading.Decision Nat := CountyEqualization.excludeWaterRights.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2,a3))
    ⟨"2125",[alternative d (a0 && a1) (a2-a3) (a2) rfl]⟩

def recordedEqualizationFrom1717Rule := readPlan recordedEqualizationFrom1717Plan
theorem recordedEqualizationFrom1717_cases (k : String) (x : RecordedEqualizationFrom1717Question) (v : Judgments Finding) :
    resolve (recordedEqualizationFrom1717Rule k) x = some v ↔ permits (recordedEqualizationFrom1717Rule k) x v :=
  prescribed_effect _ _ _
end TaxLaw.SingleDecisionsLaw
