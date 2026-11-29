import TaxLaw.DistributionTests
import TaxLaw.DomesticDecedent
namespace TaxLaw.JointCondition
open Lean
open Succession
structure Passes where
  will : Bool
  inherits : Bool
  dowerCurtesyOrSubstitute : Bool
  priorTransfer : Bool
  jointWithSurvivorship : Bool
  appointedOrDefaultOfDecedentsPower : Bool
  entitledToLifeProceeds : Bool
  deriving Repr,ToJson,FromJson
def passes (q : Passes) :=
  q.will || q.inherits || q.dowerCurtesyOrSubstitute || q.priorTransfer ||
   q.jointWithSurvivorship || q.appointedOrDefaultOfDecedentsPower || q.entitledToLifeProceeds

theorem from_decedent (x : Passes) :
    preview byDeath [(49,x.will),(50,x.inherits),(51,x.dowerCurtesyOrSubstitute),
      (52,x.priorTransfer),(53,x.jointWithSurvivorship),(54,x.appointedOrDefaultOfDecedentsPower),
      (55,x.entitledToLifeProceeds)] = some .trueOnly ↔ passes x := by
  apply_list byDeath
  simp [passes]; grind

-- This rule concerns the competing person for (b)(1)(A),(B).
-- It does not deem the main spouse to have received an interest.
def competing (qualifiedB5Or6 : Bool) (otherPerson : Option Bool) :=
  !qualifiedB5Or6 && otherPerson.getD true
def barredB1 (otherwiseTerminable acquiredByTrusteeOrExecutor
              competingBeneficiary inadequatePayment laterEnjoyment : Bool) :=
  otherwiseTerminable && (acquiredByTrusteeOrExecutor ||
     (competingBeneficiary && inadequatePayment && laterEnjoyment))
theorem indeterminate_beneficiary (exceptional : Bool) :
    barredB1 true false (competing exceptional none) true true = !exceptional ∧
    barredB1 true true false false false := by cases exceptional <;> decide

structure SpousePortion where
  facts : SpouseTransfer
  transferMethod : Passes
  includedInGross : Nat
  deriving Repr,ToJson,FromJson
def includible (x : SpousePortion) :=
  {x.facts with spouseAndInterestPasses := x.facts.spouseAndInterestPasses && passes x.transferMethod,
                netValue := min x.includedInGross x.facts.netValue}
theorem marital_ceiling (x : SpousePortion) :
    spouseValue false (includible x) ≤ x.includedInGross ∧
    (passes x.transferMethod = false → spouseValue false (includible x) = 0) := by
  simp only [spouseValue,spouseAllows,includible]
  grind

def addSpousal (b : Allowances) (xs : List SpousePortion) :=
  {b with survivor := b.survivor ++ xs.map includible}
theorem deduction_change (e : EstateYear) (gross : Nat) (a : Allowances) (xs : List SpousePortion) :
    (worksheet e gross (addSpousal a xs)).deduction =
      (worksheet e gross a).deduction + ((xs.map includible).map (spouseValue false)).sum := by
  simp only [worksheet,allDeduct,addSpousal,preferences,List.map_append,List.sum_append]
  omega

structure EstateGift where
  year : EstateYear
  newPortions : List SpousePortion
  distinctPortionsAndTitlesVerified : Bool
  deriving Repr,ToJson,FromJson
abbrev EstateAmount := Succession.EstateDetail
def evaluateEstate (x : EstateGift) : Except String EstateAmount :=
  if x.year.alternateElect || !x.distinctPortionsAndTitlesVerified then
    .error "Verify separate spousal portions and use death-date values."
  else resolveEstate {x.year with normal := addSpousal x.year.normal x.newPortions}
def survivorExample (jointRight : Bool) (included : Nat) : EstateGift :=
  ⟨ordinaryYear 16490000,[⟨married 1600000,⟨false,false,false,false,jointRight,false,false⟩,included⟩],true⟩
end TaxLaw.JointCondition
