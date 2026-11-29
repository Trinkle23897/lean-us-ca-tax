import TaxLaw.RetailLease
namespace TaxLaw.ProtectedLaw
open Lean
-- Federal Reg. 1.110-1. A disjoint amount of spending
-- on qualified work. No combination of mismatched tax years.
structure Outlay where
 expressInLease : Bool
 ancillaryWithLeaseOrDuringTerm : Bool
 ancillaryExecutedBeforePayment : Bool
 qualifiedInYear : Nat
 nextEightAndAHalfMonths : Nat
 refundedPriorUnDepreciated : Nat
 otherLaterOrPreviouslyDepreciated : Nat
 allowanceForThisWork : Nat
 lesseeWrittenNoticeOfLess? : Option Nat
 deriving Repr,ToJson,FromJson
def costRule (x : Outlay) :=
 let exp:=x.qualifiedInYear+x.nextEightAndAHalfMonths+x.refundedPriorUnDepreciated
 let lessor:=x.lesseeWrittenNoticeOfLess?.getD x.allowanceForThisWork
 if (x.expressInLease || (x.ancillaryWithLeaseOrDuringTerm && x.ancillaryExecutedBeforePayment)) &&
    lessor≤x.allowanceForThisWork then some (min exp x.allowanceForThisWork,lessor) else none
theorem timing_and_two_parties (x : Outlay) (v : Nat × Nat) :
 costRule x=some v ↔ (x.expressInLease ∨ (x.ancillaryWithLeaseOrDuringTerm ∧ x.ancillaryExecutedBeforePayment)) ∧
   v.1=min x.allowanceForThisWork (x.qualifiedInYear+x.nextEightAndAHalfMonths+x.refundedPriorUnDepreciated) ∧
   v.2≤x.allowanceForThisWork ∧ v.2=x.lesseeWrittenNoticeOfLess?.getD x.allowanceForThisWork := by
 simp [costRule];grind
structure LeaseInformation where
 timelyReturnIncludingExtensions : Bool
 statementForThisLease : Bool
 filerNameIncludingRequiredParentEINAndYear : Bool
 otherNameParentIfApplicableAddressAndEIN : Bool
 retailLocationMallAndStore : Bool
 allowanceAmount : Bool
 amountExcludedOrTreatedAsLessorNonresidentialProperty : Bool
 otherPrescribedInformation : Bool
 deriving Repr,ToJson,FromJson
def filed110 (p : LeaseInformation) :=
 p.timelyReturnIncludingExtensions && p.statementForThisLease &&
 p.filerNameIncludingRequiredParentEINAndYear && p.otherNameParentIfApplicableAddressAndEIN &&
 p.retailLocationMallAndStore && p.allowanceAmount && p.amountExcludedOrTreatedAsLessorNonresidentialProperty &&
 p.otherPrescribedInformation
theorem each_lease (p : LeaseInformation) (v : Bool) :
 some (filed110 p)=some v ↔
 (v=true ↔ p.timelyReturnIncludingExtensions ∧ p.statementForThisLease ∧
   p.filerNameIncludingRequiredParentEINAndYear ∧ p.otherNameParentIfApplicableAddressAndEIN ∧
   p.retailLocationMallAndStore ∧ p.allowanceAmount ∧ p.amountExcludedOrTreatedAsLessorNonresidentialProperty ∧
   p.otherPrescribedInformation) := by
 simp [filed110,ExclusionLaw.sameAnswer v];grind
end TaxLaw.ProtectedLaw
