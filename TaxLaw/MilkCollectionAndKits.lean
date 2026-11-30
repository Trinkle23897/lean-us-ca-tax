import TaxLaw.TaxableRemainder
namespace TaxLaw.SaleExemptionsLaw
open Lean
open Products California
structure PumpOrder where
 bought : Date
 goods : Nursing
 deriving Repr,ToJson,FromJson

def pumpPeriod (x : PumpOrder) := 20240401 ≤ x.bought.stamp && x.bought.stamp < 20290401

def nursingLimit : Nursing → Bool
 | .accessoryOrNursingBra statutoryKit => !statutoryKit
 | .kit hasPump extras cost total => !hasPump || !extras || 100*cost ≥ 10*total
 | _ => false

def consistentPrice : Nursing → Bool
 | .kit _ _ cost total => cost≤total && total>0
 | _ => true

def lactationAward (x : PumpOrder) :=
 if x.bought.valid && consistentPrice x.goods then some (pump x.bought x.goods) else none

theorem kit_and_supplies (x : PumpOrder) (b : Bool) :
 lactationAward x=some b ↔ x.bought.valid ∧ consistentPrice x.goods ∧
   (b ↔ pumpPeriod x ∧ ¬nursingLimit x.goods) := by
 cases n : x.goods <;> simp [lactationAward,n,pump,nursingLimit,pumpPeriod] <;> grind

def oneKit (other : Nat) : PumpOrder := ⟨⟨2025,7,1⟩,.kit true true other 10000⟩

/-- Report deadline in §6370.2(c)(2). The officer may request information.
All document predicates refer to the report as actually submitted. -/
structure ProgramReport where
 submittedOn : Date
 reviewedEffectiveness : Bool
 conformsTo9795 : Bool
 toAssemblyRevenueAndTaxation : Bool
 toSenateGovernanceAndFinance : Bool
 recommendsModifyExtendOrExpire : Bool
 assessesMoreTargetedFamilyAccess : Bool
 deriving Repr,ToJson,FromJson

def reportComplete (x : ProgramReport) :=
 x.reviewedEffectiveness && x.conformsTo9795 && x.toAssemblyRevenueAndTaxation &&
 x.toSenateGovernanceAndFinance && x.recommendsModifyExtendOrExpire && x.assessesMoreTargetedFamilyAccess

def lactationReport (x : ProgramReport) :=
 if x.submittedOn.valid then some (reportComplete x && x.submittedOn.stamp≤20270701) else none

theorem review_and_both_committees (x : ProgramReport) (b : Bool) :
 lactationReport x=some b ↔ x.submittedOn.valid ∧ (b ↔
   reportComplete x ∧ x.submittedOn.stamp ≤ 20270701) := by
 simp [lactationReport];grind
end TaxLaw.SaleExemptionsLaw
