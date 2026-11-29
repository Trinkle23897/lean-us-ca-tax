import TaxLaw.InCaseOfConflict
namespace TaxLaw.ConstructionLaw
open Lean
/-- Corporations Code §191(d). The foreign status, purposes, capacity
    and all California contacts have to be established separately. -/
inductive LoanContact where
 | acquireLoanInterest (fromOutside : Bool)
 | inspectOrAppraiseSecurity (officerOrEmployee residentHere officeForThatPurpose : Bool)
 | ownOrEnforceLoan
 | restructureOrTransfer (fromOutside : Bool)
 | servicingContract (qualifiedHere subsidiaryOrParent commonManagement : Bool)
 | takeTitleOrRetainPendingOrderlyDisposition
 | necessaryOrAppropriateToListedAct
 | other
 deriving Repr,DecidableEq,ToJson,FromJson
def limited : LoanContact → Bool
 | .acquireLoanInterest a | .restructureOrTransfer a => a
 | .inspectOrAppraiseSecurity a b c | .servicingContract a b c => a && !b && !c
 | .other => false
 | _ => true
theorem contacts_allowed (a : LoanContact) :
 limited a ↔ a ∈ [.acquireLoanInterest true,.inspectOrAppraiseSecurity true false false,
    .ownOrEnforceLoan,.restructureOrTransfer true,.servicingContract true false false,
    .takeTitleOrRetainPendingOrderlyDisposition,.necessaryOrAppropriateToListedAct] := by
  cases a <;> simp [limited,and_assoc]
structure ForeignLending where
  foreignLendingInstitutionInAuthorizedCapacity : Bool
  qualifiedHere : Bool
  stateActivities : List LoanContact
  allContactsIdentified : Bool
  deriving Repr,ToJson,FromJson
structure LoanEffect where
  theseActivitiesAloneProtectedUnder2104 : Bool
  serviceThroughSecretaryAndStatementDueByJune30 : Bool
  grantsPermissionToOpenOffice : Bool
  deriving Repr,DecidableEq,ToJson
def outOfState (q : ForeignLending) : Option LoanEffect :=
 if !q.foreignLendingInstitutionInAuthorizedCapacity || !q.allContactsIdentified ||
   !(q.stateActivities.any limited) then none
 else some ⟨q.stateActivities.all limited,!q.qualifiedHere,false⟩
theorem service_or_protection (x : ForeignLending) (v : LoanEffect) :
 outOfState x=some v ↔ x.allContactsIdentified ∧ x.foreignLendingInstitutionInAuthorizedCapacity ∧
    (∃ a ∈ x.stateActivities, limited a) ∧
    (v.theseActivitiesAloneProtectedUnder2104=true ↔ ∀ a∈x.stateActivities, limited a) ∧
    (v.serviceThroughSecretaryAndStatementDueByJune30=true ↔ ¬x.qualifiedHere) ∧
    v.grantsPermissionToOpenOffice=false := by
 cases v; simp [outOfState];grind
end TaxLaw.ConstructionLaw
