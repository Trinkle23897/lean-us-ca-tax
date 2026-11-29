import TaxLaw.WindowsForOldStock
namespace TaxLaw.SubSLaw
open Lean
/-- One shareholder exits. Transfer list includes every transferee
    earlier in the same year. Use all shareholders for a redemption. -/
structure BookElection where
 ended : Bool
 corporationAgrees : Bool
 prescribedManner : Bool
 allHolders : List Nat
 whoLeaves : Nat
 earlierAndFinalTransferees : List Nat
 transferredAnyToCompany : Bool
 signedBy : List Nat
 deriving Repr,ToJson,FromJson
def affected (e : BookElection) :=
 if e.transferredAnyToCompany then e.allHolders else e.whoLeaves::e.earlierAndFinalTransferees
def separateBooks (e : BookElection) :=
 e.ended && e.corporationAgrees && e.prescribedManner && (affected e).all e.signedBy.contains
theorem consent_set (e : BookElection) (v : Bool) :
 some (separateBooks e)=some v ↔ (v=true ↔
   e.ended ∧ e.corporationAgrees ∧ e.prescribedManner ∧
    (e.transferredAnyToCompany → ∀ i∈e.allHolders,i∈e.signedBy) ∧
    (¬e.transferredAnyToCompany → e.whoLeaves∈e.signedBy ∧
       ∀ i∈e.earlierAndFinalTransferees,i∈e.signedBy)) := by
 cases v <;>cases z:e.transferredAnyToCompany <;>
    simp [separateBooks,affected,z] <;>grind
def ordinarySeller (redeemed : Bool) : BookElection :=
 ⟨true,true,true,[1,2,3],1,[2],redeemed,[1,2]⟩
def proRated (x : SmallFirm.Schedule) :=
 if SmallFirm.validDates x then some (SmallFirm.daysOf x) else none
theorem allocate_all (x : SmallFirm.Schedule) (v : SmallFirm.Allocation) :
 proRated x=some v ↔ SmallFirm.validDates x ∧ v=SmallFirm.daysOf x ∧
   (v.closeBooks=true ↔ x.requestedTermination ∧ x.allAffectedAndCompanyConsented ∧ x.sellerShares=x.sold) ∧
   v.continuing+v.departing+v.incoming=x.earnedThroughTransfer+x.laterEarned ∧
   v.continuing=(SmallFirm.daysOf {x with requestedTermination:=false}).continuing := by
 have m:=(SmallFirm.periods_conserve x)
 constructor
 · unfold proRated
   split<;>try simp
   rintro rfl
   exact ⟨by assumption,rfl,by simp [SmallFirm.daysOf,SmallFirm.agreement,and_assoc],m⟩
 · rintro ⟨h,rfl,_⟩
   simp [proRated,h]
end TaxLaw.SubSLaw
