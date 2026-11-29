import TaxLaw.ScholarShare
namespace TaxLaw.ExclusionLaw
open Lean
-- Annual eligible expenses after tax-free assistance and §25A.
-- Include benefits in kind in the aggregate for this beneficiary.
-- Allocation among 529/530 draws is a taxpayer decision.
structure Allocation529 where
  calendarYear : Nat
  schoolMaintained : Bool
  eligibleBeforeReductions : Nat
  assistance25Ag2 : Nat
  usedForCredits25A : Nat
  paidInQualifiedBenefits : Nat
  distributedCash529 : Nat
  distributedCash530 : Nat
  assignedTo530 : Nat
  deriving Repr, ToJson, FromJson
def netSchool (x : Allocation529) := x.eligibleBeforeReductions-x.assistance25Ag2-x.usedForCredits25A
def assignCash (x : Allocation529) : Option (Nat × Nat × Nat) :=
 let net:=netSchool x
 let use:=min net (x.paidInQualifiedBenefits+x.distributedCash529+x.distributedCash530)
 if x.calendarYear<2002 || (x.schoolMaintained && x.calendarYear<2004) ||
    x.assignedTo530>x.distributedCash530 || x.paidInQualifiedBenefits+x.assignedTo530>use ||
    use>x.paidInQualifiedBenefits+x.assignedTo530+x.distributedCash529 then none
 else some (x.paidInQualifiedBenefits,use-x.paidInQualifiedBenefits-x.assignedTo530,x.assignedTo530)
theorem allocate_once (x : Allocation529) (v : Nat × Nat × Nat) :
 assignCash x=some v ↔ 2002≤x.calendarYear ∧ (x.schoolMaintained → 2004≤x.calendarYear) ∧
 v.1=x.paidInQualifiedBenefits ∧ v.2.2=x.assignedTo530 ∧
 v.2.2≤x.distributedCash530 ∧ v.2.1≤x.distributedCash529 ∧
 v.1+v.2.1+v.2.2=min (x.eligibleBeforeReductions-(x.assistance25Ag2+x.usedForCredits25A))
                            (x.paidInQualifiedBenefits+x.distributedCash529+x.distributedCash530) := by
 rcases v with ⟨c,b,a⟩;simp [assignCash,netSchool];grind

-- One reconciled distribution, ordinary earnings treatment.
-- .allocatedXX gives exception expenses traced to this portion.
structure Draw where
  payment : Savings.Facts
  expensesNetOfOtherUses : Savings.Expenses
  deriving Repr,ToJson,FromJson

def BasisAndIncome (ca : Bool) (p : Savings.Facts) (eligible : Nat) (v : Savings.Charge) : Prop :=
 v.qualifying=min p.total eligible ∧
 v.exemptEarnings = min p.earnings ((p.earnings*v.qualifying+p.total/2)/p.total) ∧
 v.taxableEarnings+v.exemptEarnings=p.earnings ∧
 v.capitalReturned+v.taxableEarnings+v.exemptEarnings=p.total ∧
 v.subjectToIncrease=min v.taxableEarnings
     (p.earnings-Savings.taxFree p (eligible+Savings.relief ca p)) ∧
 v.additionalTax=if ca then (v.subjectToIncrease+20)/40 else (v.subjectToIncrease+5)/10

theorem distribution_parts (ca : Bool) (p : Savings.Facts) (q : Nat)
 (w : p.earnings≤p.total) (v : Savings.Charge) :
 Savings.charge ca p q=v ↔ BasisAndIncome ca p q v := by
 cases v; cases ca <;>
    simp [Savings.charge,Savings.taxFree,Savings.rounded,BasisAndIncome,Nat.min_comm] <;> grind
def chargeSchool (ca : Bool) (x : Draw) :=
 let p:=Savings.Transfer.education x.payment x.expensesNetOfOtherUses
 if Savings.valid p then some (Savings.college ca p) else none
theorem on_earnings (ca : Bool) (x : Draw) (v : Savings.Charge) :
 chargeSchool ca x=some v ↔ Savings.valid (.education x.payment x.expensesNetOfOtherUses) ∧
 BasisAndIncome ca x.payment (Savings.allowed ca x.payment.date x.expensesNetOfOtherUses) v := by
 by_cases a : Savings.valid (.education x.payment x.expensesNetOfOtherUses)=true
 · have t : x.payment.earnings≤x.payment.total := by simp [Savings.valid,Savings.factsOk] at a; grind
   simp [chargeSchool,Savings.college,a,distribution_parts _ _ _ t]
 · simp [chargeSchool,a]
def companyPlan (x : Draw) := (chargeSchool true x).map Savings.Charge.taxableEarnings
theorem company_amount (x : Draw) (v : Nat) :
 companyPlan x=some v ↔ Savings.valid (.education x.payment x.expensesNetOfOtherUses) ∧
 ∃ t, BasisAndIncome true x.payment (Savings.allowed true x.payment.date x.expensesNetOfOtherUses) t ∧
      t.taxableEarnings=v := by
 simp [companyPlan,on_earnings]
 grind
def tutoring (d : Nat) (related : Bool) : Draw :=
 let t:=tutor d related
 ⟨⟨t.date,12000,3000,.none,0,0⟩,classAllowance t⟩
end TaxLaw.ExclusionLaw
