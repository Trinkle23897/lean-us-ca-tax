import TaxLaw.DecreeReturn
import TaxLaw.SpousalRelief
namespace TaxLaw.OrdinaryBase
open Lean
open Lists
structure Transfer66 where
  relevantEarnedIncomePaidDirectlyOrIndirectlyBeforeClose : Bool
  solelyDischargeChildSupport : Bool
  deMinimisUnderRegulation : Bool
  deriving Repr,ToJson,FromJson
def transferred66 (useRegulation : Bool) (s : Transfer66) :=
  s.relevantEarnedIncomePaidDirectlyOrIndirectlyBeforeClose &&
    !(useRegulation && (s.solelyDischargeChildSupport || s.deMinimisUnderRegulation))
def apart66 (m a j e : Bool) (records : List Transfer66) (regulation : Bool) :=
  Community.rule66a m a j e (records.any (transferred66 regulation))
theorem apart_conditions (s : Definitions.Shared) :
    Lists.read (.logic .allOf) [1,2,5,6] (evidenceFor
      [(1,s.marriedAtAnyPoint),(2,s.apartEveryDay && s.noJointYearStartingOrEndingHere),
       (5,s.earnedCommunity911),(6,!s.earnedTransferredInYear)]) =
      .resolved (.test (.condition (Definitions.shared s).use879.isSome)) := by
  evaluate_group
  simp [Definitions.shared,Community.rule66a,Bool.and_assoc]; grind
theorem support_transfer (p : Transfer66) (l : List Transfer66) (m a j e : Bool)
    (support : p.solelyDischargeChildSupport = true ∨ p.deMinimisUnderRegulation = true) :
    apart66 m a j e (p::l) true = apart66 m a j e l true := by
  cases support <;> simp_all [apart66,transferred66]

def federalOmission (s : Returns.Separate) (belongsToOther879 : Bool) :=
  Definitions.shared ⟨true,false,s.notJoint,false,false,.remainder,s.actedSolelyEntitled,
   s.notifiedNatureAndAmountBeforeExtendedDueDate,
   s.notJoint && s.communityOmission && belongsToOther879,s.noReasonOrKnowledge,
   s.inequitableToInclude,s.inequitableTaxOrDeficiency⟩
theorem four_omission_facts (s : Returns.Separate) (other : Bool) :
    Lists.read (.logic .allOf) [10,11,12,13] (evidenceFor
      [(10,s.notJoint),(11,s.communityOmission && other),
       (12,s.noReasonOrKnowledge),(13,s.inequitableToInclude)]) =
      .resolved (.test (.condition (federalOmission s other).mustIncludeInsteadInOtherSpouse)) := by
  evaluate_group; simp [federalOmission,Definitions.shared,Bool.and_assoc]
theorem no_federal_filter_CA (s : Returns.Separate) (b : Bool) :
    let us := federalOmission s b
    let ca := Returns.omission s
    us.mustIncludeInsteadInOtherSpouse = (ca.shiftToOther && b) ∧
    us.secretaryMayDisallowBenefits = ca.mayDisallowCommunityBenefits ∧
    (ca.shiftToOther → !b → s.inequitableTaxOrDeficiency →
        !ca.mayRelieve ∧ us.secretaryMayRelieveWholeOrPart) := by
  simp [federalOmission,Definitions.shared,Returns.omission]; grind

def regulation18534 (promulgatedUnder66c statutoryConflict ftbConflict : Bool) :=
  promulgatedUnder66c && !statutoryConflict && !ftbConflict
def amended18534 (arisesAfterEffectiveDate unpaidAsOfEffectiveDate : Bool) :=
  arisesAfterEffectiveDate || unpaidAsOfEffectiveDate
theorem conflict_and_older_tax (ftb federal unpaid : Bool) :
    !regulation18534 federal true ftb ∧ !regulation18534 federal ftb true ∧
       amended18534 false unpaid = unpaid := by simp [regulation18534,amended18534]
end TaxLaw.OrdinaryBase
