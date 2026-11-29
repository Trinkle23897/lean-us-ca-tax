import TaxLaw.HsaRollover
namespace TaxLaw.ExclusionLaw
open Lean
open EmployeePlan
def Parity (h relative : Bool) (a b : Participant) : Prop :=
 let x:=a.contribution*denom relative b
 let y:=b.contribution*denom relative a
 (x=y) ∨ (h ∧ ((a.highlyPaid ∧ ¬b.highlyPaid ∧ x<y) ∨
                      (b.highlyPaid ∧ ¬a.highlyPaid ∧ y<x)))
theorem waiver_for_rank (h r : Bool) (a b : Participant) :
 pairwise h r a b ↔ Parity h r a b := by
 cases h <;> cases x : a.highlyPaid <;> cases y : b.highlyPaid <;> simp [Parity,pairwise,x,y] <;> omega
def ParityGroup (h : Bool) (g : List Participant) : Prop :=
 (∀ a∈g, ∀ b∈g, Parity h false a b) ∨ (∀ a∈g, ∀ b∈g, Parity h true a b)
theorem whole_group (h : Bool) (g : List Participant) :
 comparableGroup h g ↔ ParityGroup h g := by
 simp [comparableGroup,ParityGroup,waiver_for_rank,or_comm]
def AllGroups (e : EmployerAccount) :=
 ∀ (f part : Bool), ParityGroup e.hsaNotArcher
     (e.comparableEmployees.filter fun p=> (p.familyPlan,decide (p.usualHours<30)) == (f,part))
theorem day_and_hours (e : EmployerAccount) : comparable e ↔ AllGroups e := by
 simp [comparable,AllGroups,whole_group,category,Bool.forall_bool,and_comm]
structure Funding where
  employer : EmployerAccount
  reasonableCauseWithoutWillfulNeglect : Bool
  determinedExcessiveTaxCents : Nat
  deriving Repr, ToJson, FromJson
def waived (h : Bool) (p : Funding) :=
 let e:=p.employer
 e.hsaNotArcher==h && (e.grantedWaiverCents=0 ||
      (p.reasonableCauseWithoutWillfulNeglect && e.grantedWaiverCents≤p.determinedExcessiveTaxCents))
def afterWaiver (h : Bool) (p : Funding) :=
 if waived h p then (EmployeePlan.compare p.employer).toOption else none
def ParityTax (h : Bool) (p : Funding) (v : AccountsTax) : Prop :=
 let e:=p.employer
 waived h p ∧ e.fixedSelfOrFamilyUniformCalendarGroupConfirmedOutsideCafeteria ∧
 (e.comparableEmployees.map Participant.contribution).sum≤e.aggregateContributions ∧
 (∀ a∈e.comparableEmployees, 0<a.monthsEligible ∧ a.monthsEligible≤12 ∧ 0<a.annualDeductible) ∧
 (v.rulesMet ↔ AllGroups e) ∧
 v.grossCents=(if v.rulesMet then 0 else 35*e.aggregateContributions) ∧
 v.afterActualWaiverCents+e.grantedWaiverCents=v.grossCents
def completed (x : EmployerAccount) :=
 x.comparableEmployees.all (fun a => a.monthsEligible>0 && a.monthsEligible≤12 && a.annualDeductible>0)
def rejected (x : EmployerAccount) :=
 !x.fixedSelfOrFamilyUniformCalendarGroupConfirmedOutsideCafeteria ||
 (x.comparableEmployees.map Participant.contribution).sum > x.aggregateContributions ||
 !completed x || x.grantedWaiverCents > noncomparableCents x
theorem actual_check (e : EmployerAccount) :
 (EmployeePlan.compare e).toOption =
 if rejected e then none else some ⟨comparable e,noncomparableCents e,noncomparableCents e-e.grantedWaiverCents⟩ := by
 unfold EmployeePlan.compare
 change Except.toOption (if rejected e then _ else _) = _
 cases rejected e <;> rfl
theorem comparison_and_waiver (h : Bool) (x : Funding) (v : AccountsTax) :
 afterWaiver h x=some v ↔ ParityTax h x v := by
 have a (e : EmployerAccount) : completed e ↔
   ∀ a∈e.comparableEmployees, 0<a.monthsEligible ∧ a.monthsEligible≤12 ∧ 0<a.annualDeductible := by
     simp [completed,and_assoc]
 rcases v with ⟨k,n,b⟩
 simp [afterWaiver,actual_check,rejected,ParityTax,← a,← day_and_hours,noncomparableCents,sameAnswer k];grind

def insuredEmployer (h : Bool) (hours : Nat) : Funding :=
 ⟨accountsCompare h hours,true,0⟩

-- §4980G(c) explicitly includes dual contributors.
def authorityIncludesMixed (employeeAccountProgramsHSAandMSA : Bool × Bool) :=
 (Mandate.prescribe,employeeAccountProgramsHSAandMSA.1 && employeeAccountProgramsHSAandMSA.2)
theorem includes_mixed_regulations (p : Bool × Bool) (v : Mandate × Bool) :
 some (authorityIncludesMixed p)=some v ↔ v.1=.prescribe ∧ (v.2=true ↔ p.1 ∧ p.2) := by
 cases v; simp [authorityIncludesMixed];grind
end TaxLaw.ExclusionLaw
