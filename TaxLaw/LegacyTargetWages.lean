import TaxLaw.OpportunityWages
namespace TaxLaw.StateCreditLaw
open Lean
open Incentives (Targeted jobEligible jobs)
open California (Date)

structure OldHire where
  began : Date
  certified328 : Bool
  workdayOfRequestOrReceipt : Nat
  preliminaryWrittenByStart : Bool
  relatedIndividualTrustOrDependent : Bool
  constructiveCorpOwnershipBP : Nat
  dependentOfOwner : Bool
  priorUncertified : Bool
  optedOut : Bool
  wageYear : Nat
  predecessorAndCurrent : List (Date × PayrollItem)
  priorCredit : Nat
  deriving Repr,ToJson,FromJson

def within24 (x : OldHire) (v : Date × PayrollItem) :=
  if v.1.year=x.wageYear ∧ x.began.stamp≤v.1.stamp ∧ v.1.stamp<x.began.stamp+20000
  then qualifiedWage false v.2 else 0

def targetHire (x : OldHire) : Targeted :=
  ⟨x.began,x.certified328,x.workdayOfRequestOrReceipt,x.preliminaryWrittenByStart,
   x.relatedIndividualTrustOrDependent,x.constructiveCorpOwnershipBP>5000 && x.dependentOfOwner,
   x.priorUncertified || x.optedOut,(x.predecessorAndCurrent.map (within24 x)).sum,x.priorCredit⟩

def wagesDocumented (x : OldHire) :=
  x.began.valid && x.predecessorAndCurrent.all (·.1.valid) && x.constructiveCorpOwnershipBP≤10000 &&
  x.priorCredit≤600 && (x.began.month != 2 || x.began.day != 29)

def historicHire (firm : Bool) (x : OldHire) : Option (Nat × Nat) :=
  if wagesDocumented x then
     let k := targetHire x
     some (if jobEligible firm k then jobs k else 0,0)
  else none

def AdmittedHire (firm : Bool) (x : OldHire) : Prop :=
  x.began.valid ∧ x.began.stamp≤19931231 ∧ x.certified328 ∧
  (x.workdayOfRequestOrReceipt≤1 ∨ (x.preliminaryWrittenByStart ∧ x.workdayOfRequestOrReceipt≤5)) ∧
  ¬x.priorUncertified ∧ ¬x.optedOut ∧
  (if firm then ¬x.dependentOfOwner ∨ x.constructiveCorpOwnershipBP≤5000
   else ¬x.relatedIndividualTrustOrDependent)

theorem old_wage_caps (firm : Bool) (x : OldHire) (v : Nat × Nat) :
    historicHire firm x=some v ↔ wagesDocumented x ∧ v.2=0 ∧
     ((AdmittedHire firm x ∧
       v.1=min (600-x.priorCredit) (min 300 (((x.predecessorAndCurrent.map (within24 x)).sum+5)/10))) ∨
      (¬AdmittedHire firm x ∧ v.1=0)) := by
   have h : jobEligible firm (targetHire x) ↔ AdmittedHire firm x := by
     cases firm <;> simp [jobEligible,targetHire,AdmittedHire] <;> grind
   have limit (n : Nat) : (min 3000 n+5)/10=min 300 ((n+5)/10) := by omega
   rw [←h]
   cases v
   unfold historicHire
   simp [jobs,DRD.ratio,limit,targetHire];grind

structure Election where
  unextendedLastDay : Date
  madeOrRevoked : Date
  prescribedForm : Bool
  deriving Repr,ToJson,FromJson

def electionDeadline (state : Bool) (x : Election) : Option (Nat × Bool) :=
  let expires := x.unextendedLastDay.stamp + (if state then 40000 else 30000)
  if !x.unextendedLastDay.valid || !x.madeOrRevoked.valid ||
      (x.unextendedLastDay.month==2 && x.unextendedLastDay.day==29) then none
  else some (expires,x.prescribedForm && x.madeOrRevoked.stamp<expires)

theorem unextended_election (state : Bool) (x : Election) (v : Nat × Bool) :
    electionDeadline state x=some v ↔ x.unextendedLastDay.valid ∧ x.madeOrRevoked.valid ∧
    (x.unextendedLastDay.month≠2 ∨ x.unextendedLastDay.day≠29) ∧
    v.1=x.unextendedLastDay.stamp+10000*(if state then 4 else 3) ∧
    (v.2 ↔ x.prescribedForm ∧ x.madeOrRevoked.stamp<v.1) := by
   cases v
   cases state <;> simp [electionDeadline] <;> grind

def earlierEmployee (year : Nat) : OldHire :=
  ⟨⟨year,12,31⟩,true,5,true,false,5000,true,false,false,year+1,
    [(⟨year+1,3,17⟩,plainPayroll 4500)],270⟩
end TaxLaw.StateCreditLaw
