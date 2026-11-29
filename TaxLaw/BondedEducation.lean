import TaxLaw.ProductionBonds
namespace TaxLaw.BondLaw
open Lean
structure Attendance where
 residesWhereVolumeDerived : Bool
 attendsInstitutionWhereVolumeDerived : Bool
 loan : Nat
 cost : Nat
 otherAvailableAssistance : Nat
 parent428BorQualifyingHealthLoansWithinAssistance : Nat
 deriving Repr,FromJson,ToJson
def localStudent (x : Attendance) :=
 x.residesWhereVolumeDerived || x.attendsInstitutionWhereVolumeDerived
def need (x : Attendance) :=
 x.cost-(x.otherAvailableAssistance-x.parent428BorQualifyingHealthLoansWithinAssistance)
def attendance (x : Attendance) := (localStudent x,need x)
theorem excluded_parent_loan (x : Attendance) (v : Bool × Nat) :
 some (attendance x)=some v ↔
 (¬v.1 ↔ ¬x.residesWhereVolumeDerived ∧ ¬x.attendsInstitutionWhereVolumeDerived) ∧
 v.2+min x.cost (x.otherAvailableAssistance-x.parent428BorQualifyingHealthLoansWithinAssistance)=x.cost := by
 rcases v with ⟨a,b⟩;simp [attendance,localStudent,need,ExclusionLaw.sameAnswer a];grind
structure EducationalIssue where
 generalProgram : Bool
 higherEducationAct : Bool
 limitOnStudentTotalAndLoanRate : Bool
 federallyGuaranteed : Bool
 mayFinanceWithoutExemptIssue : Bool
 specialAllowanceAuthorizedOrWouldBe : Bool
 discriminatesOnUSInstitutionLocation : Bool
 approvedByState : Bool
 unlistedLoansWithinNeed : Bool
 loans : List Attendance
 proceeds : Nat
 net : Nat
 non501PrivateUse : Nat
 non501PrivatePayment : Nat
 deriving Repr,FromJson,ToJson
def federalLoans (x : EducationalIssue) :=
 x.higherEducationAct && x.limitOnStudentTotalAndLoanRate && x.federallyGuaranteed &&
 x.mayFinanceWithoutExemptIssue && x.specialAllowanceAuthorizedOrWouldBe && !x.discriminatesOnUSInstitutionLocation
def stateLoans (x : EducationalIssue) :=
 x.approvedByState && x.unlistedLoansWithinNeed && x.loans.all (fun l=>l.loan≤need l)
def schoolFinanced (x : EducationalIssue) := ((x.loans.filter localStudent).map Attendance.loan).sum
-- Private amounts after treating exempt-purpose, non-UBIT uses
-- of §501(c)(3) organizations as governmental.
def tuitionBond (x : EducationalIssue) :=
 let hea:=federalLoans x
 Issue.creditPurpose x.net (.education (schoolFinanced x) hea (x.generalProgram && (hea || stateLoans x))
   (10*min x.non501PrivateUse x.non501PrivatePayment>x.proceeds)) == .studentLoan
theorem federal_route_first (x : EducationalIssue) (v : Bool) :
 some (tuitionBond x)=some v ↔ (v ↔
 x.generalProgram ∧ (10*x.non501PrivateUse≤x.proceeds ∨ 10*x.non501PrivatePayment≤x.proceeds) ∧
 0<x.net ∧ schoolFinanced x≤x.net ∧
 (if federalLoans x then 10*schoolFinanced x≥9*x.net
 else x.approvedByState ∧ x.unlistedLoansWithinNeed ∧ (∀ l∈x.loans,l.loan≤need l) ∧ 20*schoolFinanced x≥19*x.net)) := by
 unfold tuitionBond
 cases federalLoans x <;> simp [ExclusionLaw.sameAnswer v,Issue.creditPurpose,Issue.percentAtLeast,stateLoans] <;> grind
def stateSchool (hea : Bool) : EducationalIssue :=
 ⟨true,hea,true,true,true,true,false,true,true,[⟨false,true,92000,98000,66000,60000⟩],100000,100000,10000,13000⟩
end TaxLaw.BondLaw
