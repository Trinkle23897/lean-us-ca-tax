import TaxLaw.NexusAmounts
import TaxLaw.Procedure
namespace TaxLaw.EnterpriseLaw
open Lean
open California (Date)
-- Staff counts in the two statutory categories are disjoint. If
-- unitary, list the rest of the group. School-only attendance is
-- a separate activity and does not become a procurement function.
structure Staff where
  ordinaryProcurement : Nat
  outsidePlantConstructionOrModification : Nat
  dutiesLimitedToStatutoryProcurementOrAdvice : Bool
  deriving Repr,ToJson,FromJson
structure OfficeTest where
  outsideUseBySelfOrAffiliateOnly : Bool
  employeesAttendingSchoolOnly : Bool
  otherActivities : Bool
  applicant : Staff
  otherUnitaryMembers : List Staff
  totalApplicantEmployeesInCA : Nat
  deriving Repr,ToJson,FromJson
def groupOf (p : OfficeTest) := p.applicant :: p.otherUnitaryMembers
def usualStaff (p : OfficeTest) := ((groupOf p).map Staff.ordinaryProcurement).sum
def plantStaff (p : OfficeTest) := ((groupOf p).map Staff.outsidePlantConstructionOrModification).sum
def staffOK (p : OfficeTest) :=
    p.totalApplicantEmployeesInCA ≥ p.applicant.ordinaryProcurement+p.applicant.outsidePlantConstructionOrModification &&
      (p.outsideUseBySelfOrAffiliateOnly || p.applicant.ordinaryProcurement+p.applicant.outsidePlantConstructionOrModification == 0)
def canAsk (p : OfficeTest) :=
   !p.otherActivities &&
   if p.outsideUseBySelfOrAffiliateOnly then
     (groupOf p).all Staff.dutiesLimitedToStatutoryProcurementOrAdvice &&
     usualStaff p ≤ 100 && usualStaff p + plantStaff p ≤ 200
   else p.employeesAttendingSchoolOnly
def OfficeEligible (p : OfficeTest) :=
   ¬p.otherActivities ∧ (p.outsideUseBySelfOrAffiliateOnly ∨ p.employeesAttendingSchoolOnly) ∧
    (p.outsideUseBySelfOrAffiliateOnly → usualStaff p ≤ 100 ∧ plantStaff p ≤ 200 ∧
      usualStaff p + plantStaff p ≤ 200 ∧ ∀ s ∈ groupOf p,s.dutiesLimitedToStatutoryProcurementOrAdvice)
theorem all_companies (p : OfficeTest) : canAsk p ↔ OfficeEligible p := by
   cases v : p.outsideUseBySelfOrAffiliateOnly <;> simp [canAsk,OfficeEligible,v];grind
structure Determination where
  effective : Date
  metCriteriaOnOrBefore19780101 : Bool
  continuousComplianceSinceGrant : Bool
  noChapter2Business : Bool
  noChapter3Source : Bool
  deriving Repr,ToJson,FromJson
structure Petition where
  corporation : OfficeTest
  petitionFiled : Bool
  determinationFTB : Option Determination
  asOf : Date
  fiscalYearEnd : Date
  deriving Repr,ToJson,FromJson
def withinTerm (q : Petition) (d : Determination) :=
   d.continuousComplianceSinceGrant && d.effective.stamp ≤ q.asOf.stamp &&
    (d.metCriteriaOnOrBefore19780101 || q.asOf.stamp < (Procedure.months d.effective 60).stamp)
def inForce (q : Petition) :=
   q.determinationFTB.filter fun d => 19940101 ≤ q.asOf.stamp && canAsk q.corporation && withinTerm q d
def LiveOrder (q : Petition) (d : Determination) :=
   19940101 ≤ q.asOf.stamp ∧ OfficeEligible q.corporation ∧ q.determinationFTB = some d ∧
   d.continuousComplianceSinceGrant ∧ d.effective.stamp ≤ q.asOf.stamp ∧
   (d.metCriteriaOnOrBefore19780101 ∨ q.asOf.stamp < (Procedure.months d.effective 60).stamp)
theorem remains_five_years (q : Petition) (d : Determination) :
    inForce q = some d ↔ LiveOrder q d := by
   simp only [inForce,LiveOrder,←all_companies,withinTerm]
   cases q.determinationFTB <;> simp [Option.filter];grind
end TaxLaw.EnterpriseLaw
