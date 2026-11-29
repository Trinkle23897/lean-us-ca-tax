import TaxLaw.ReserveBasis
namespace TaxLaw.DamageLaw
open Lean
open Financial
structure QuarterEnd where
 atStamp : Nat
 nonperformingByFederalRegulator : Nat
 equityForRegulator : Nat
 deriving Repr,FromJson,ToJson
structure Distress where
 quartersIncludingWholeGroupIfMember : List QuarterEnd
 lastDayOfYearOrPrescribedInstallmentDate : Nat
 inDisqualificationYear : Bool
 firstYearElectionBP : Nat
 deriving Repr,FromJson,ToJson
def availableQuarters (x : Distress) :=
 x.quartersIncludingWholeGroupIfMember.filter fun q=>q.atStamp≤x.lastDayOfYearOrPrescribedInstallmentDate
def impaired (x : Distress) := ((availableQuarters x).map QuarterEnd.nonperformingByFederalRegulator).sum
def capital (x : Distress) := ((availableQuarters x).map QuarterEnd.equityForRegulator).sum
def postpone (x : Distress) :=
 if capital x==0 then none else some (paused x.inDisqualificationYear x.firstYearElectionBP (impaired x) (capital x))
theorem first_election (x : Distress) (v : Bool) :
 postpone x=some v ↔ capital x>0 ∧ (v ↔
 (x.inDisqualificationYear→x.firstYearElectionBP≤1000) ∧ 100*impaired x>75*capital x) := by
 cases v <;> simp [postpone,paused] <;> grind
-- A suspended year does not consume an installment.
-- Each member of the group makes a separate election.
structure Transition where
 net481a : Nat
 firstMemberBP : Nat
 suspendedBefore : List Bool
 suspendedNow : Bool
 deriving Repr,FromJson,ToJson
def indexYear (x : Transition) := x.suspendedBefore.count false
def installments (x : Transition) :=
 let n:=indexYear x
 if x.suspendedNow || n≥4 then (n,0)
 else (n+1,(newMethod x.net481a x.firstMemberBP)[n]?.getD 0)
theorem wait_is_not_a_year (x : Transition) (v : Nat × Nat) :
 some (installments x)=some v ↔
 if x.suspendedNow ∨ 4≤indexYear x then v=(indexYear x,0) else
 v.1=indexYear x+1 ∧ (newMethod x.net481a x.firstMemberBP)[indexYear x]?=some v.2 := by
 have length : (newMethod x.net481a x.firstMemberBP).length=4:=rfl
 by_cases h:indexYear x≥4
 · simp [installments,h];grind
 · have t:indexYear x<(newMethod x.net481a x.firstMemberBP).length:=by omega
   rcases v with ⟨a,b⟩;simp [installments,h,List.getElem?_eq_getElem t];grind
-- Separate election for old loans. Reserve available before
-- charges, and year-end principal after losses and repayments.
structure Runoff where
 validMemberElectionYearOfDisqualification : Bool
 reserve : Nat
 lossesOnLoansHeldDayOne : Nat
 theirClosingPrincipal : Nat
 deriving Repr,FromJson,ToJson
def retainReserve (x : Runoff) :=
 if !x.validMemberElectionYearOfDisqualification then none else
 let charged:=min x.lossesOnLoansHeldDayOne x.reserve
 let after:=x.reserve-charged
 some (charged,after-x.theirClosingPrincipal,min after x.theirClosingPrincipal)
theorem oldest_loans (x : Runoff) (v : Nat × Nat × Nat) :
 some (retainReserve x)=some (some v) ↔
 x.validMemberElectionYearOfDisqualification ∧ v.1=min x.reserve x.lossesOnLoansHeldDayOne ∧
 v.1+v.2.1+v.2.2=x.reserve ∧ v.2.2=min x.theirClosingPrincipal (x.reserve-v.1) := by
 rcases v with ⟨a,b,c⟩;simp [retainReserve];grind
def loanRules (x : Runoff) :=
 -- True means §481 conversion with consent; otherwise use
 -- the runoff ledger with no deductions for new additions.
 (!x.validMemberElectionYearOfDisqualification,retainReserve x)
theorem alternative_method (x : Runoff) (v : Bool × Option (Nat × Nat × Nat)) :
 some (loanRules x)=some v ↔ (v.1 ↔ ¬x.validMemberElectionYearOfDisqualification) ∧ v.2=retainReserve x := by
 rcases v with ⟨a,b⟩;simp [loanRules];grind
end TaxLaw.DamageLaw
