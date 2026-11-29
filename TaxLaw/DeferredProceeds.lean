import TaxLaw.ReacquiredInstrument
namespace TaxLaw.ExclusionLaw
open Lean
-- An ordered tranche and its predecessors. Unit is
-- 1/totalProceeds dollars so no early division rounds partial use.
-- For an actual or deemed replacement use share 1/1.
structure Discount108 where
 election : Rebuy
 usedForReacquisitionDirectlyOrIndirectly : Nat
 totalProceeds : Nat
 deductionOtherwiseAllowedAccruingYear : Nat
 earlierPrePeriodDiscount : Nat
 tranche : Nat
 relevantIncome : Nat
 deriving Repr, ToJson, FromJson
def deferOID (x : Discount108) : Option (Nat × Nat) :=
 let m:=x.usedForReacquisitionDirectlyOrIndirectly
 let d:=x.totalProceeds
 if d=0 ∨ d<m ∨ (eligibleRebuy false x.election).isNone then none else
 let cap:=x.relevantIncome*d
 let used:=min cap (m*x.earlierPrePeriodDiscount)
 some (if x.deductionOtherwiseAllowedAccruingYear<2014 then min (cap-used) (m*x.tranche) else 0,d)

def OrderOID (x : Discount108) (v : Nat × Nat) : Prop :=
 let m:=x.usedForReacquisitionDirectlyOrIndirectly
 let cap:=x.relevantIncome*x.totalProceeds
 ValidElection x.election ∧ v.2=x.totalProceeds ∧ 0<v.2 ∧ m≤v.2 ∧
 (if x.deductionOtherwiseAllowedAccruingYear≥2014 then v.1=0 else
 v.1+min cap (m*x.earlierPrePeriodDiscount)=min cap (m*(x.earlierPrePeriodDiscount+x.tranche)))
theorem tranche_first (x : Discount108) (v : Nat × Nat) :
 deferOID x=some v ↔ OrderOID x v := by
 have k := (federal_only false x.election _).mp rfl
 rcases v with ⟨a,b⟩
 cases h : eligibleRebuy false x.election <;>
   simp [deferOID,OrderOID,h,Nat.mul_add] at * <;> grind
def partialOID : Discount108 := ⟨redeemedBond,2,3,2011,9000,8000,7500⟩

-- One §704 distributive share. Amounts use a common exact
-- denomination. Gain is what §731 would cause absent deferral.
structure PartnerDebt where
 partnerImmediatelyBefore : Bool
 gain731ByDecreaseOf752 : Nat
 decreaseFromDischarge : Nat
 deferredShareIfImmediatelyIncluded704 : Nat
 recognizedPrior : Nat
 recognizedNow : Nat
 deriving Repr, ToJson, FromJson
def liability (x : PartnerDebt) : Option (Nat × Nat × Nat) :=
 if !x.partnerImmediatelyBefore ||
    x.gain731ByDecreaseOf752>x.decreaseFromDischarge ||
    x.recognizedPrior+x.recognizedNow>x.deferredShareIfImmediatelyIncluded704 then none else
 some (x.deferredShareIfImmediatelyIncluded704, x.decreaseFromDischarge-x.gain731ByDecreaseOf752,
  min x.recognizedNow (x.gain731ByDecreaseOf752-x.recognizedPrior))
theorem follows_recognition (x : PartnerDebt) (v : Nat × Nat × Nat) :
 liability x=some v ↔ x.partnerImmediatelyBefore ∧
 v.1=x.deferredShareIfImmediatelyIncluded704 ∧ x.recognizedPrior+x.recognizedNow≤v.1 ∧
 v.2.1+x.gain731ByDecreaseOf752=x.decreaseFromDischarge ∧
 v.2.2+min x.recognizedPrior x.gain731ByDecreaseOf752 =
     min (x.recognizedPrior+x.recognizedNow) x.gain731ByDecreaseOf752 := by
 rcases v with ⟨a,b,c⟩; simp [liability];grind

inductive RegulatoryClause where
  | qualificationsRealDebt | relatedAcquisitionAdjustTransactions | partnershipCreditorSimilarRules
  | appropriateAcceleration | subsequentReporting | passThroughAndDeferredDeductions | otherNecessary108i
  deriving Repr,ToJson,FromJson,DecidableEq
inductive Mandate where | prescribe | underPrescribedRules | mayPrescribe
 deriving Repr,ToJson,DecidableEq
def exercise : RegulatoryClause → Mandate
 | .qualificationsRealDebt | .relatedAcquisitionAdjustTransactions => .prescribe
 | .partnershipCreditorSimilarRules => .underPrescribedRules
 | _ => .mayPrescribe
theorem regulatory_power (x : RegulatoryClause) (v : Mandate) :
 some (exercise x)=some v ↔ match v with
  | .prescribe => x=.qualificationsRealDebt ∨ x=.relatedAcquisitionAdjustTransactions
  | .underPrescribedRules => x=.partnershipCreditorSimilarRules
  | .mayPrescribe => x∈[.appropriateAcceleration,.subsequentReporting,.passThroughAndDeferredDeductions,.otherNecessary108i] := by
 cases x <;> cases v <;> simp [exercise]
end TaxLaw.ExclusionLaw
