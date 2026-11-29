import TaxLaw.PrivateProceeds
namespace TaxLaw.FinancingLaw
open Lean
-- Proportional shares use positive, unrounded common units.
-- Government-only joint agencies must run the test per member.
structure Service where
 entireRelevantAreaServedWithSameOutputForTenYearsIgnoringPre19871014 : Bool
 contiguousGeneralAnnexation : Bool
 annexedOpenToEntirePublic : Bool
 previousYearEndServiceAreaIncludingEarlierQualifiedAnnexations : Nat
 annexedArea : Nat
 priorYearEndSameTypeCapacity : Nat
 acquiredAndOtherQualifyingCapacityForAnnexation : Nat
 deriving Repr,ToJson,FromJson
def qualifiesAnnex (x : Service) :=
 x.entireRelevantAreaServedWithSameOutputForTenYearsIgnoringPre19871014 &&
 x.contiguousGeneralAnnexation && x.annexedOpenToEntirePublic &&
 (10*x.annexedArea≤x.previousYearEndServiceAreaIncludingEarlierQualifiedAnnexations ||
  10*x.acquiredAndOtherQualifyingCapacityForAnnexation≤x.priorYearEndSameTypeCapacity)
theorem capacity_substitutes_for_size (x : Service) (v : Bool) :
 some (qualifiesAnnex x)=some v ↔ (v ↔ x.entireRelevantAreaServedWithSameOutputForTenYearsIgnoringPre19871014 ∧
 x.contiguousGeneralAnnexation ∧ x.annexedOpenToEntirePublic ∧
 (x.annexedArea>x.previousYearEndServiceAreaIncludingEarlierQualifiedAnnexations/10 →
 x.acquiredAndOtherQualifyingCapacityForAnnexation≤x.priorYearEndSameTypeCapacity/10)) := by
 simp [qualifiesAnnex,ExclusionLaw.sameAnswer v];grind
structure Utility where
 priorNonGovernmentOutputUseOrHoldingFrom19871014 : Bool
 suppliesWater : Bool
 convertedToNonOutput : Bool
 nuclearOutputFunction : Bool
 exemptFrom148b2PrepaidGasOrElectricity : Bool
 totalOutput : Nat
 consumedInQualifiedAndQualifyingAnnexedAreas : Nat
 memberProceeds : Nat
 deriving Repr,ToJson,FromJson
def utilityCost (x : Utility) :=
 if x.priorNonGovernmentOutputUseOrHoldingFrom19871014 && !x.suppliesWater &&
  (!x.convertedToNonOutput || x.nuclearOutputFunction) && !x.exemptFrom148b2PrepaidGasOrElectricity &&
  !Issue.percentAtLeast 95 x.consumedInQualifiedAndQualifyingAnnexedAreas x.totalOutput
 then x.memberProceeds else 0
theorem isolated_acquisition (x : Utility) (v : Nat) :
 some (utilityCost x)=some v ↔
 if ¬x.priorNonGovernmentOutputUseOrHoldingFrom19871014 ∨ x.suppliesWater ∨
   x.exemptFrom148b2PrepaidGasOrElectricity ∨ (x.convertedToNonOutput ∧ ¬x.nuclearOutputFunction) ∨
   (0<x.totalOutput ∧ x.consumedInQualifiedAndQualifyingAnnexedAreas≤x.totalOutput ∧
      20*x.consumedInQualifiedAndQualifyingAnnexedAreas≥19*x.totalOutput)
 then v=0 else v=x.memberProceeds := by
 simp [utilityCost,Issue.percentAtLeast];grind
-- (d)(5) relieves only 147(c),(d) and the "local" qualifier in
-- 142(a)(8). Other use, loan and qualification tests survive.
def isolated (x : Alt.PrivateUse) := Alt.specialOutput x
theorem only_output (x : Alt.PrivateUse) (v : Bool) :
 some (isolated x)=some v ↔ (v ↔
 ExcessLoan x.proceeds x.purchasesOfNonGovernmentOutputNotExcepted ∧
 ¬Business x ∧ ¬ExcessLoan x.proceeds x.privateLoansNotExcepted) := by
 have h:=alternative_tests x
 simp [isolated,Alt.specialOutput,Alt.outputAcquisition,Alt.loanOrOutput,ExclusionLaw.sameAnswer v]
 grind [ExcessLoan]
def utilityPurchase (cost : Nat) : Alt.PrivateUse :=
 {(Alt.selectExample false) with purchasesOfNonGovernmentOutputNotExcepted:=cost}
end TaxLaw.FinancingLaw
