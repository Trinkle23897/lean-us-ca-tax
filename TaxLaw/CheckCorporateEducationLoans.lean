import TaxLaw.CheckCorporateAssessment
import TaxLaw.EducationalLoansAndDonations

namespace TaxLaw.CheckCorporate
open Lean StatutoryCheck

inductive Borrower where
  | schoolDistrict | universityOfCalifornia | calStateUniversity
  | privateOrParochialSecondary | veteransHospital | nonprofitInstitutionOrFacility | other
  deriving Repr, ToJson, FromJson, DecidableEq

structure CourseLoan where
  retailerIsLender : Bool
  borrower : Borrower
  motorVehicle : Bool
  districtRunsEducationalProgram : Bool
  exclusivelyForApprovedTeacherCertificationDriverProgramOfUniversity : Bool
  trainingSchoolIsAccreditedPrivateOrParochialSecondary : Bool
  solelyDriverTrainingInStateApprovedRegularCourse : Bool
  disabledVeteranInstructionInSpeciallyEquippedVehicles : Bool
  firstOtherUseBeyondSaleRetentionDemonstrationDisplay : Option California.Date
  priceToRetailerCents : Nat
  deriving Repr, ToJson, FromJson

def schoolLoan (x : CourseLoan) :=
  let training := x.motorVehicle && x.trainingSchoolIsAccreditedPrivateOrParochialSecondary &&
    x.solelyDriverTrainingInStateApprovedRegularCourse
  x.retailerIsLender && (training || match x.borrower with
  | .schoolDistrict => x.districtRunsEducationalProgram
  | .universityOfCalifornia | .calStateUniversity =>
      x.motorVehicle && x.exclusivelyForApprovedTeacherCertificationDriverProgramOfUniversity
  | .veteransHospital | .nonprofitInstitutionOrFacility =>
      x.motorVehicle && x.disabledVeteranInstructionInSpeciallyEquippedVehicles
  | .privateOrParochialSecondary | .other => false)

def ExemptLoan (x : CourseLoan) :=
  x.retailerIsLender ∧
  ((x.borrower = .schoolDistrict ∧ x.districtRunsEducationalProgram) ∨
  (x.motorVehicle ∧
    (((x.borrower = .universityOfCalifornia ∨ x.borrower = .calStateUniversity) ∧
       x.exclusivelyForApprovedTeacherCertificationDriverProgramOfUniversity) ∨
     (x.trainingSchoolIsAccreditedPrivateOrParochialSecondary ∧ x.solelyDriverTrainingInStateApprovedRegularCourse) ∨
     ((x.borrower = .nonprofitInstitutionOrFacility ∨ x.borrower = .veteransHospital) ∧
       x.disabledVeteranInstructionInSpeciallyEquippedVehicles))))

theorem may_lend (x : CourseLoan) : schoolLoan x ↔ ExemptLoan x := by
  cases h : x.borrower <;> simp [schoolLoan,h,ExemptLoan] <;> grind

structure RetailerTaxOnLoan where
  exemptLoan : Bool
  ownUseDateAndCostBase : Option (Nat × Nat)
  deriving Repr, ToJson, DecidableEq

def loanDayGap := "首次挪作他用的有效日期"

def borrowed (x : CourseLoan) : Outcome RetailerTaxOnLoan :=
  if !schoolLoan x then .outside
  else match x.firstOtherUseBeyondSaleRetentionDemonstrationDisplay with
    | none => .ordinary ⟨true,none⟩
    | some d => if d.valid then .special ⟨true,some (d.stamp,x.priceToRetailerCents)⟩ else .needs loanDayGap

def TaxableRetailUse (x : CourseLoan) (y : Outcome RetailerTaxOnLoan) :=
  (¬ExemptLoan x ∧ y = .outside) ∨
  (ExemptLoan x ∧
   ((x.firstOtherUseBeyondSaleRetentionDemonstrationDisplay = none ∧ y = .ordinary ⟨true,none⟩) ∨
    ∃ d, x.firstOtherUseBeyondSaleRetentionDemonstrationDisplay = some d ∧
      ((d.valid ∧ y = .special ⟨true,some (d.stamp,x.priceToRetailerCents)⟩) ∨
       (¬d.valid ∧ y = .needs loanDayGap))))

theorem cost_at_first_use (x : CourseLoan) (y : Outcome RetailerTaxOnLoan) :
    borrowed x = y ↔ TaxableRetailUse x y := by
  simp only [TaxableRetailUse,←may_lend]
  cases a : schoolLoan x <;> cases date : x.firstOtherUseBeyondSaleRetentionDemonstrationDisplay <;>
    simp [borrowed,date,a] <;> grind

def courseLending := rule TaxableRetailUse borrowed cost_at_first_use
  ⟨true,.schoolDistrict,false,true,false,false,false,false,some ⟨2025,4,8⟩,62000⟩
theorem instructor_borrowing_for_school :
    borrowed ⟨true,.other,true,false,false,true,true,false,none,340000⟩ =
      .ordinary ⟨true,none⟩ := by decide +kernel

end TaxLaw.CheckCorporate
