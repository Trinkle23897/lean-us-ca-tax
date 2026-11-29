import TaxLaw.PreDeathBenefits
namespace TaxLaw.ProtectedLaw
open Lean
open Proceeds
deriving instance Repr,FromJson,ToJson for SafetyOfficer
-- Calendar years. Only the portion attributable to service
-- as a public safety officer. The section 1204 determinations
-- refer to the version expressly identified in §101(h).
def officerAmount (ca : Bool) (x : SafetyOfficer) : Option Nat :=
 if !x.died.valid || x.died.year>x.yearPaid || x.portionFromOfficerService>x.survivorAnnuity then none
 else some (if official ca x then x.portionFromOfficerService else 0)
def EligibleOfficer (ca : Bool) (x : SafetyOfficer) : Prop :=
 (x.died.year≥1997 ∨ (ca=false ∧ x.yearPaid≥2002)) ∧
 x.plan401aGovernment ∧ x.currentFormerSpouseOrChild ∧ x.lineOfDuty ∧
 x.intentionalMisconductOrIntendedDeath=false ∧ x.voluntaryIntoxication=false ∧
 x.grossNegligence=false ∧ x.payeeContributedSubstantially=false
theorem date_and_conduct (ca : Bool) (x : SafetyOfficer) (v : Nat) :
 officerAmount ca x=some v ↔ x.died.valid ∧ x.died.year≤x.yearPaid ∧
 x.portionFromOfficerService≤x.survivorAnnuity ∧
 (EligibleOfficer ca x → v=x.portionFromOfficerService) ∧
 (¬EligibleOfficer ca x → v=0) := by
 have h : official ca x ↔ EligibleOfficer ca x ∧ x.died.valid ∧ x.died.year≤x.yearPaid := by
    simp [EligibleOfficer,official];grind
 simp [officerAmount,h];grind
def survivorBefore : SafetyOfficer :=
 ⟨⟨1996,12,31⟩,2025,true,true,true,false,false,false,false,13500,12500⟩

-- §101(i) employer payments, including a self-employed
-- individual per §401(c)(1). Post-2002 tax years only.
structure DeceasedWorker where
 died : California.Date
 calendarYearPaid : Nat
 employerByReasonOfEmployeeDeathIncluding401c1 : Bool
 victim692d4 : Bool
 astronautInLineOfDuty : Bool
 total : Nat
 payableWithoutSpecialCircumstance : Nat
 qualified401aExempt501aIncidentalWithinPayable : Nat
 deriving Repr,ToJson,FromJson
def byOccupation (x : DeceasedWorker) :=
 if !x.died.valid || x.died.year>x.calendarYearPaid || x.calendarYearPaid<2003 ||
    x.qualified401aExempt501aIncidentalWithinPayable>x.payableWithoutSpecialCircumstance ||
    x.payableWithoutSpecialCircumstance>x.total then none
 else some (if x.employerByReasonOfEmployeeDeathIncluding401c1 &&
     (x.victim692d4 || (x.astronautInLineOfDuty && x.died.year≥2003))
   then x.total-(x.payableWithoutSpecialCircumstance-x.qualified401aExempt501aIncidentalWithinPayable) else 0)
theorem incremental_and_incidental (x : DeceasedWorker) (v : Nat) :
 byOccupation x=some v ↔ x.died.valid ∧ x.calendarYearPaid≥max 2003 x.died.year ∧
   x.qualified401aExempt501aIncidentalWithinPayable≤x.payableWithoutSpecialCircumstance ∧
   x.payableWithoutSpecialCircumstance≤x.total ∧
 (if x.employerByReasonOfEmployeeDeathIncluding401c1 ∧
    (x.victim692d4 ∨ (x.died.year>2002 ∧ x.astronautInLineOfDuty)) then
    v+x.payableWithoutSpecialCircumstance=x.total+x.qualified401aExempt501aIncidentalWithinPayable
  else v=0) := by simp [byOccupation];grind
end TaxLaw.ProtectedLaw
