import TaxLaw.AgencyAndProgram
namespace TaxLaw.ProtectedLaw
open Lean
open Redress
structure Writing where
 beforeNativeCorporationReceived : Bool
 assignedInWritingToSettlementTrust : Bool
 specifiedOneOrMorePaymentsAmountAndScopeWithReasonableParticularity : Bool
 fixedDollarsOrPercentage : Bool
 statedPerpetuityOrTerm : Bool
 revocable? : Option Bool
 deriving Repr,ToJson,FromJson
def sufficient (x : Writing) :=
 x.beforeNativeCorporationReceived && x.assignedInWritingToSettlementTrust &&
 x.specifiedOneOrMorePaymentsAmountAndScopeWithReasonableParticularity &&
 x.fixedDollarsOrPercentage && x.statedPerpetuityOrTerm && x.revocable?.isSome
theorem must_specify (x : Writing) (v : Bool) :
 some (sufficient x)=some v ↔
 (v ↔ x.beforeNativeCorporationReceived ∧ x.assignedInWritingToSettlementTrust ∧
  x.specifiedOneOrMorePaymentsAmountAndScopeWithReasonableParticularity ∧
  x.fixedDollarsOrPercentage ∧ x.statedPerpetuityOrTerm ∧
  (x.revocable?=some false ∨ x.revocable?=some true)) := by
 cases h : x.revocable? <;> simp [sufficient,h,ExclusionLaw.sameAnswer v];grind
def trustPayment (x : Alaska) := if assignment x then some (taxedOnce x) else none
theorem character_when_received (x : Alaska) (v : Transfer) :
 trustPayment x=some v ↔ x.between646hParties ∧ x.ANCSApayment ∧
 x.writtenAndSpecifiedAmountScopeDurationAndRevocability ∧ ¬x.corporationReceivedBeforeAssignment ∧
 v.corporationExcludes=x.assigned ∧ v.trustIncludes=x.receivedThisYearByTrust ∧
 v.trustIncludes≤v.corporationExcludes ∧ v.trustCharacter=x.character ∧ v.corporateDeduction=0 := by
 cases v; simp [trustPayment,assignment,taxedOnce];grind

theorem cross_codes (x : FederalExemption) (v : String) :
 some (Redress.authority x)=some v ↔
 ((x=.overseasLoss ∧ v="5 USC 5943") ∨ (x=.veterans ∧ v="38 USC 5301") ∨
  (x=.shipContractor ∧ v="46 USC 53507") ∨ (x=.reserveBank ∧ v="12 USC 531") ∨
  (x=.medalPension ∧ v="38 USC 1562(a)-(c)") ∨ (x=.publicHealthOfficers ∧ v="42 USC 213")) := by
 cases x <;> simp [Redress.authority,eq_comm]
end TaxLaw.ProtectedLaw
