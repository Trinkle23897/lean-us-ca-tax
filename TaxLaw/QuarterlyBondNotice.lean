import TaxLaw.GuaranteeByFederalUnit
namespace TaxLaw.BondLaw
open Lean
open California (Date)
def due8038 (d : Date) : Date :=
 if d.month≤3 then ⟨d.year,5,15⟩ else if d.month≤6 then ⟨d.year,8,15⟩
 else if d.month≤9 then ⟨d.year,11,15⟩ else ⟨d.year+1,2,15⟩
theorem close_of_quarter (d v : Date) :
 some (due8038 d)=some v ↔
 (d.month≤3 ∧ v=⟨d.year,5,15⟩) ∨ (3<d.month ∧ d.month≤6 ∧ v=⟨d.year,8,15⟩) ∨
 (6<d.month ∧ d.month≤9 ∧ v=⟨d.year,11,15⟩) ∨ (9<d.month ∧ v=⟨d.year+1,2,15⟩) := by
 simp [due8038];grind
inductive Information where
 | issuerIdentity | issueAndEachBondTermsNetProceedsCostsReserves | representativeOrReferendum
 | initialPrincipalUsersParentsAnd144DeemedUsers | propertyFinanced
 | certificationDesignatedStateOfficialOrGovernor | otherAsRequired
 deriving DecidableEq,Repr,FromJson,ToJson
def allItems : List Information :=
 [.issuerIdentity,.issueAndEachBondTermsNetProceedsCostsReserves,.representativeOrReferendum,
   .initialPrincipalUsersParentsAnd144DeemedUsers,.propertyFinanced,
   .certificationDesignatedStateOfficialOrGovernor,.otherAsRequired]
structure Notice where
 issued : Date
 privateBond : Bool
 approvalNecessary : Bool
 certificationNecessary146 : Bool
 ordinaryDeadlineAfter7503 : Date
 willfulNeglect : Bool
 grantedExtension? : Option Date
 dispensed : List Information
 separateAuthorizedLaterTimes : List (Information × Date)
 suppliedCompletely : List (Information × Date)
 deriving Repr,FromJson,ToJson
def requireItem (x : Notice) (i : Information) :=
 !x.dispensed.contains i && match i with
 | .representativeOrReferendum=> x.privateBond && x.approvalNecessary
 | .initialPrincipalUsersParentsAnd144DeemedUsers=>x.privateBond
 | .certificationDesignatedStateOfficialOrGovernor=>x.certificationNecessary146
 | _=>true
def onTime (x : Notice) (i : Information) (t : Date) :=
 t.valid && x.issued.stamp≤t.stamp &&
 (t.stamp≤x.ordinaryDeadlineAfter7503.stamp ||
 (!x.willfulNeglect && x.grantedExtension?.any (fun d=>d.valid && t.stamp≤d.stamp)) ||
 x.separateAuthorizedLaterTimes.any (fun u=>u.1==i && u.2.valid && t.stamp≤u.2.stamp))
def itemPresent (x : Notice) (i : Information) :=
 x.suppliedCompletely.any (fun c=>c.1==i && onTime x i c.2)
def omissions (x : Notice) :=
 if !x.issued.valid || !x.ordinaryDeadlineAfter7503.valid || x.ordinaryDeadlineAfter7503.stamp<(due8038 x.issued).stamp
 then none else some (allItems.filter (fun i=>requireItem x i && !itemPresent x i))
theorem no_early_filing (x : Notice) (t : Date) (beforeIssue : t.stamp<x.issued.stamp) (i : Information) :
 ¬onTime x i t := by simp [onTime];grind
theorem complete_contents (x : Notice) (v : List Information) :
 omissions x=some v ↔ x.issued.valid ∧ x.ordinaryDeadlineAfter7503.valid ∧
 x.ordinaryDeadlineAfter7503.stamp≥(due8038 x.issued).stamp ∧
 v=allItems.filter (fun k=>requireItem x k && !itemPresent x k) := by
 simp [omissions];grind
theorem list_each_failure (x : Notice) (v : List Information) (ok : omissions x=some v) (i : Information) :
 i∈v ↔ requireItem x i ∧ ¬∃ d, (i,d)∈x.suppliedCompletely ∧ onTime x i d := by
 have h:=((complete_contents x v).mp ok).2.2.2
 have t:i∈allItems:=by cases i <;>decide
 rw [h]
 simp [itemPresent,t];grind
def sparse (privateIssue : Bool) : Notice :=
 let d:Date:=⟨2025,5,15⟩
 ⟨⟨2025,1,8⟩,privateIssue,true,false,d,false,none,[],[],
 [(.issuerIdentity,d),(.issueAndEachBondTermsNetProceedsCostsReserves,d),(.propertyFinanced,d),(.otherAsRequired,d)]⟩
end TaxLaw.BondLaw
