import TaxLaw.CorporateLossOrdering
namespace TaxLaw.CarryLaw
open Lean
open Loss
deriving instance ToJson,FromJson for Region
deriving instance ToJson,FromJson,Repr for Factors,Zone
-- A valid prior election sticks. Historical eligibility under
-- the specified earlier versions must be resolved separately.
structure SpecialProgram where
 eligibleNowOrUnder20141130Text : Bool
 priorValidElectionForThisYear : Bool
 pre1997ParagraphAorBAndPreviouslyElected : Bool
 timelyOriginalWithStatement : Bool
 governedBy25101or25101_15 : Bool
 exemptFinancialLARZ : Bool
 historicalFederalJLossStateRecognized : Bool
 deriving ToJson,FromJson,Repr
structure SpecialEffect where
 irrevocable : Bool
 disregardOrdinaryYearBarAndPercentage : Bool
 apply25108 : Bool
 corporateBAndCDisplaced : Bool
 oldJUsesAandB : Bool
 preservePre1997 : Bool
 deriving ToJson,Repr,DecidableEq
def localElection (corp : Bool) (x : SpecialProgram) : SpecialEffect :=
 let old:=x.pre1997ParagraphAorBAndPreviouslyElected
 let yes:=old || x.priorValidElectionForThisYear || (x.eligibleNowOrUnder20141130Text && x.timelyOriginalWithStatement)
 let c:=corp && yes
 ⟨yes,yes,c && x.governedBy25101or25101_15 && !x.exemptFinancialLARZ,
  c,c && x.historicalFederalJLossStateRecognized,old⟩
def LocalElection (corp : Bool) (x : SpecialProgram) (v : SpecialEffect) :=
 (v.irrevocable ↔ x.pre1997ParagraphAorBAndPreviouslyElected ∨ x.priorValidElectionForThisYear ∨
                     (x.eligibleNowOrUnder20141130Text ∧ x.timelyOriginalWithStatement)) ∧
 v.disregardOrdinaryYearBarAndPercentage=v.irrevocable ∧
 (v.apply25108 ↔ corp ∧ v.irrevocable ∧ x.governedBy25101or25101_15 ∧ ¬x.exemptFinancialLARZ) ∧
 (v.corporateBAndCDisplaced ↔ corp ∧ v.irrevocable) ∧
 (v.oldJUsesAandB ↔ v.corporateBAndCDisplaced ∧ x.historicalFederalJLossStateRecognized) ∧
 v.preservePre1997=x.pre1997ParagraphAorBAndPreviouslyElected
theorem irrevocable_program (corp : Bool) (x : SpecialProgram) (v : SpecialEffect) :
 some (localElection corp x)=some v ↔ LocalElection corp x v := by
 cases v;simp [localElection,LocalElection];grind

def shareInZone (x : Nat × Factors) := apportioned x.1 x.2
theorem two_factors (x : Nat × Factors) (k : Nat) :
 shareInZone x=some k ↔
 let m:=x.2
 let den:=2*m.propertyCA*m.payrollCA
 den>0 ∧ m.propertyThere≤m.propertyCA ∧ m.payrollThere≤m.payrollCA ∧
 k=(x.1*(m.propertyThere*m.payrollCA+m.payrollThere*m.propertyCA)+den/2)/den := by
 simp [shareInZone,apportioned];grind
-- First qualifying §7102(c) determination after December 1, 1994,
-- and first §7104 exclusion of the area from the amended designation.
def exclusion (x : Option Nat × Option Nat) : Option Nat :=
 match x.1.filter (fun d=>d>19941201),x.2 with
 | none,y=>y
 | p,none=>p
 | some u,some v=>some (min u v)
theorem earlier_exclusion (x : Option Nat × Option Nat) (a : Option Nat) :
 some (exclusion x)=some a ↔
 let t:=x.1.filter (fun d=>d>19941201)
 (t=none → a=x.2) ∧ (x.2=none → a=t) ∧
 (∀ u v, t=some u → x.2=some v → a=some (min u v)) := by
 unfold exclusion
 cases h:x.1.filter (fun d=>d>19941201) <;>cases x.2 <;>simp [eq_comm]

structure Situs where
 source : Zone
 year : Nat
 verifiedExtraYears : Nat
 originalAreaUnused : Nat
 totalCaliforniaActivityIncome : Nat
 factorsThisYear : Factors
 suspended : Bool
 -- Confirmation is required for the year for which use is sought.
 affectedFarmConfirmedThisYearByAgency : Bool
 deriving ToJson,FromJson,Repr
def qualifyAtSource (corp farm : Bool) (x : Situs) :=
 let z:=x.source
 z.company==corp && z.area==(if farm then .affectedFarm else .larz) &&
  sourceEligible z && (!farm || x.affectedFarmConfirmedThisYearByAgency)
def useHere (corp farm : Bool) (x : Situs) : Option (Nat × Nat) :=
 if !qualifyAtSource corp farm x then some (0,0) else
 let z:=x.source
 (apportioned x.totalCaliforniaActivityIncome x.factorsThisYear).map fun cap=>
   (lastLocal z+x.verifiedExtraYears,useLocal z x.year x.verifiedExtraYears x.originalAreaUnused cap x.suspended)
def LocalUse (corp farm : Bool) (x : Situs) (v : Nat × Nat) :=
 let z:=x.source
 (¬qualifyAtSource corp farm x ∧ v=(0,0)) ∨
 (qualifyAtSource corp farm x ∧ ∃ cap, apportioned x.totalCaliforniaActivityIncome x.factorsThisYear=some cap ∧
   v.1=lastLocal z+x.verifiedExtraYears ∧
   v.2=(if ¬x.suspended ∧ z.starts.year<x.year ∧ x.year≤v.1 then min x.originalAreaUnused cap else 0))
theorem continuing_use (corp farm : Bool) (x : Situs) (v : Nat × Nat) :
 useHere corp farm x=some v ↔ LocalUse corp farm x v := by
 cases v
 by_cases ok:qualifyAtSource corp farm x=true
 · have g:sourceEligible x.source=true:=by simp [qualifyAtSource] at ok;grind
   simp [useHere,LocalUse,useLocal,Option.map_eq_some_iff,ok,g,and_assoc];grind
 · simp [useHere,ok,LocalUse];grind
def localFarm (corp farm : Bool) : Situs :=
 let z:Zone:= ⟨corp,if farm then .affectedFarm else .larz,
   ⟨if farm then 2001 else 1996,1,1⟩,⟨if farm then 2001 else 1994,1,1⟩,none,1998,true,false,farm,true,true⟩
 ⟨z,2004,0,22000,80000,⟨15000,50000,10000,50000⟩,false,true⟩
end TaxLaw.CarryLaw
