import TaxLaw.OneIDPerChild
import TaxLaw.Recertification
import TaxLaw.StateEarnedRows
namespace TaxLaw.ParentLaw
open Lean
open TaxCode.Individual FilingCredit
structure Working where
  gate : Gate
  childrenWithRequiredInformation : Nat
  disqualifyingInvestmentIncome : Nat
  earned : Int
  agi : Int
  deriving Repr,ToJson,FromJson
def Eligible (x : Gate) : Prop :=
    x.period ≠ .otherShort ∧ ¬x.barred32 ∧ ¬x.taxpayerChildOfAnother ∧ ¬x.election911 ∧
    (x.nraAnyPartOfYear → x.treatedResident6013gOrH) ∧ x.allFilerNumbersReported32 ∧
    (x.married7703a → x.joint ∨ (x.qcBeforeIdentification > 0 ∧ x.apart ≠ .noException)) ∧
    (x.qcBeforeIdentification = 0 →
       x.requiredPrincipalAbodeTest ∧ x.filerOrJointSpouseAgeTest ∧ ¬x.claimableDependent)
theorem all_requirements (x : Gate) : filingEligible x = true ↔ Eligible x := by
  simp [filingEligible,basicEligible,separated,Eligible]
  grind
def canCompute (x : Working) :=
  x.childrenWithRequiredInformation ≤ x.gate.qcBeforeIdentification &&
   (!x.gate.joint || x.gate.married7703a)
def workAmount (x : Working) :=
  if filingEligible x.gate && x.disqualifyingInvestmentIncome ≤ 11950 then
    D.eicWorksheet x.childrenWithRequiredInformation x.gate.joint x.earned x.agi
  else 0
def allowedWork (x : Working) := if canCompute x then some (workAmount x) else none
theorem conditions_and_table (x : Working) (z : Int) :
  allowedWork x = some z ↔ canCompute x ∧
  (((¬Eligible x.gate ∨ 11950 < x.disqualifyingInvestmentIncome) ∧ z = 0) ∨
   (Eligible x.gate ∧ x.disqualifyingInvestmentIncome ≤ 11950 ∧
    worksheetA x.childrenWithRequiredInformation x.gate.joint x.earned x.agi = some z)) := by
  rw [public_worksheet]
  have d := all_requirements x.gate
  simp [allowedWork,workAmount]; grind

def workFor (c : Calendar) (b : Bool) (earned agi : Nat) : Working :=
  let r := assignedRoles c b
  let a := adult c b
  ⟨⟨.full,false,false,false,false,false,false,false,.noException,r.eligibleChild32.toNat,
      true,true,a.employmentSSN,false⟩,r.countsInFederalTable.toNat,a.taxableDepositInterest,earned,agi⟩
theorem table_count_guard (c : Calendar) (b : Bool) (e t : Nat) : canCompute (workFor c b e t) := by
  simp only [canCompute,workFor,assignedRoles,expectedRoles]
  by_cases h : residentChild c b <;> by_cases id : c.childEmploymentSSN <;> simp [h,id]
def eicSample := workFor (sharedCase 146 true) true 28000 28000

def permittedAgain (which : FamilyOfCredit) (x : Disallowance) :=
   if x.credit == which then some (recertify x) else none
def SeriousError (x : Disallowance) :=
    (∃ k ∈ x.fraudWindowBase, k+1 ≤ x.yearOfClaim ∧ x.yearOfClaim ≤ k+10) ∨
    (∃ k ∈ x.recklessWindowBase, k+1 ≤ x.yearOfClaim ∧ x.yearOfClaim ≤ k+2)
theorem effect_of_error (kind : FamilyOfCredit) (x : Disallowance) (v : FilingCredit.Action) :
   permittedAgain kind x = some v ↔ x.credit = kind ∧
    (v.blockedThisYear ↔ SeriousError x) ∧
    (v.attach8862IfSeekingCredit ↔ ¬ SeriousError x ∧ newProof x) ∧
    (v.mayProceedSubjectToOrdinaryEligibility ↔ ¬v.blockedThisYear ∧
       (v.attach8862IfSeekingCredit → x.filed8862AndFurnishedRequiredProof)) := by
  have k : inWindow x ↔ SeriousError x := by
    unfold inWindow SeriousError
    cases x.fraudWindowBase <;> cases x.recklessWindowBase <;> simp [effective_period]
  have a := administrative_effect x
  cases v
  simp [permittedAgain,recertify] at *
  grind
end TaxLaw.ParentLaw
