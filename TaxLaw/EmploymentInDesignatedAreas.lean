import TaxLaw.ConsequencesOfFacilityStatus
namespace TaxLaw.StockExclusionLaw
open Lean
open Elections (Worker)
structure Training where
 section51Wages : Nat
 excludible127 : Nat
 commonControlOrOtherKin : Bool
 modifiedFractions : List Markets.Fraction
 educationOfficialsAndEmployerOperate : Bool
 age : Nat
 localProgram : Nat
 deriving Repr,FromJson,ToJson
def extraPay (x : Training) :=
 let related:=x.commonControlOrOtherKin || x.modifiedFractions.any (fun f=>10*f.owned>f.total)
 let edu:= if related then 0 else x.excludible127
 let train:= if x.educationOfficialsAndEmployerOperate && x.age<19 then x.localProgram else 0
 if x.modifiedFractions.all Markets.Fraction.valid then some (x.section51Wages+edu+train) else none
theorem payment_sources (x : Training) (v : Nat) :
 extraPay x=some v ↔ (∀ f∈x.modifiedFractions,f.valid) ∧
   v=x.section51Wages+(if !x.commonControlOrOtherKin &&
        x.modifiedFractions.all (fun f=>10*f.owned≤f.total) then x.excludible127 else 0)+
    (if x.age≤18 ∧ x.educationOfficialsAndEmployerOperate then x.localProgram else 0) := by
 have h : (x.modifiedFractions.any fun f=>10*f.owned>f.total) = false ↔
     (x.modifiedFractions.all fun f=>10*f.owned≤f.total) := by simp
 simp only [extraPay]
 by_cases a:x.modifiedFractions.any fun f=>10*f.owned>f.total <;>simp [a] at h ⊢ <;>grind

/-- The same underlying employee. Combine service with a
    §381(a) successor or mere change of form and retention. -/
def chainDays (q : Bool × Bool × Bool × Nat × Nat) :=
 let (continues,acquired,reformedWithSubstantialInterest,prior,now):=q
 if continues && (acquired || reformedWithSubstantialInterest) then prior+now else now
theorem continued_service (q : Bool × Bool × Bool × Nat × Nat) (v : Nat) :
 some (chainDays q)=some v ↔
 v=q.2.2.2.2+(if q.1 ∧ (q.2.1 ∨ q.2.2.1) then q.2.2.2.1 else 0) := by
 rcases q with ⟨a,b,c,d,e⟩;simp [chainDays];grind
def checkedWage (x : Worker) :=
 x.section51InZone≤Elections.zonePay x && x.section51InZone≤x.section51All
def QualifyingWorker (x : Worker) :=
 x.residesWorksSameActiveZone ∧ ¬x.excluded51RelatedOrOwnerOrFacility ∧ ¬x.farmingBusiness.any Elections.largeFarm ∧
 (x.employedDaysIncludingSuccessor≥90 ∨ x.stateFoundTerminatedForMisconduct ∨
     (x.terminatedDisabledBefore90 ∧ ¬x.recoveredBefore90NotOffered))
def canUse (x : Worker) := if checkedWage x then some (Elections.wages2025 x) else none
theorem no_double_credit (x : Worker) (n : Nat) :
 canUse x=some n ↔ checkedWage x ∧ n+min 15000 x.section51All≤15000 ∧
 (QualifyingWorker x → n=min (Elections.zonePay x-x.section51InZone) (15000-x.section51All)) ∧
 (¬QualifyingWorker x → n=0) := by
 have c:=Elections.coordinated_wages x
 by_cases h:QualifyingWorker x <;> simp [canUse,h] <;>
   simp [QualifyingWorker,Elections.wages2025,Elections.exception90,and_assoc] at h c ⊢ <;>grind

/-- Consolidate workers across §52 employers first. The employer
    allocations below are exact fifths of a dollar before rounding. -/
def share8844 (q : List Worker × List Nat) :=
 if q.1.all checkedWage && q.2.sum==(q.1.map Elections.wages2025).sum then
    some (Elections.credit8844 q.1,q.2) else none
theorem group_shares (q : List Worker × List Nat) (v : Nat × List Nat) :
 share8844 q=some v ↔ (∀ w∈q.1,checkedWage w) ∧
 v.2=q.2 ∧ v.2.sum=(q.1.map Elections.wages2025).sum ∧
 v.1=(20*v.2.sum+50)/100 := by
 cases v;simp [share8844,Elections.credit8844];grind
def youth (age : Nat) : Training := ⟨9500,2700,false,[⟨10,100⟩],true,age,3400⟩
def secondJob (days : Nat) : Worker := ⟨true,false,days,false,false,false,none,9500,2500,3500,2700,3400⟩
end TaxLaw.StockExclusionLaw
