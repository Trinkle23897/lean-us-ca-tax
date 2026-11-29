import TaxLaw.GroupsAtRisk
namespace TaxLaw.BarrierLaw
open Lean
open Passive
deriving instance Repr,FromJson,ToJson for GroupPeriod
-- Receipts under the equipment-leasing regulation include
-- purchasing, servicing and selling the same eligible equipment.
-- Artistic and similar arrangements, including master recordings,
-- are excluded. Supply group totals under §1563 including this
-- member. Do not pool members to apply the special 80% test.
structure Lessor where
 close : Bool
 separate1245Leasing : Bool
 artisticArrangement : Bool
 groupSales : Nat
 groupLeaseSales : Nat
 memberSales : Nat
 memberLeaseSales : Nat
 controlled1563 : Bool
 qualifiedGroupHistory : List GroupPeriod
 membersAndYearsReconciled : Bool
 deriving Repr,ToJson,FromJson
def leaseData (x : Lessor) :=
 x.membersAndYearsReconciled && x.groupSales>0 && x.groupLeaseSales≤x.groupSales &&
 x.memberLeaseSales≤x.memberSales && x.memberSales≤x.groupSales && x.memberLeaseSales≤x.groupLeaseSales &&
 (x.controlled1563 || (x.groupSales==x.memberSales && x.groupLeaseSales==x.memberLeaseSales))
def leasingFree (x : Lessor) :=
 let ordinary:=ordinaryLeasing true x.groupSales x.groupLeaseSales
 let special:=specialGroup x.controlled1563 ordinary x.qualifiedGroupHistory
 let separate:=x.close && x.separate1245Leasing && !x.artisticArrangement
 if leaseData x then some (leasingException separate special ordinary x.memberSales x.memberLeaseSales)
 else none
def EquipmentOverride (x : Lessor) :=
 x.close ∧ x.separate1245Leasing ∧ ¬x.artisticArrangement ∧
 (2*x.groupLeaseSales≥x.groupSales ∨ (x.controlled1563 ∧ x.qualifiedGroupHistory.length=3 ∧
   (∀ y∈x.qualifiedGroupHistory,3≤y.fullTimeDuringEntireYear ∧
       5≤y.transactionsByQualifiedMembers ∧ 1000000≤y.qualifiedReceipts) ∧
   0<x.memberSales ∧ 5*x.memberLeaseSales≥4*x.memberSales))
theorem group_or_member (x : Lessor) (v : Bool) :
 leasingFree x=some v ↔ leaseData x ∧ (v=true ↔ EquipmentOverride x) := by
 by_cases h:leaseData x
 · have pos:x.groupSales>0:=by simp [leaseData] at h;grind
   have eqb (b : Bool) : b=v ↔ (v=true ↔ b=true):=by cases v <;>cases b <;>decide
   simp [leasingFree,ordinaryLeasing,specialGroup,leasingException,h,EquipmentOverride,eqb,pos,
        largeLessor,enoughLessors,and_assoc]
   grind
 · simp [leasingFree,h]
theorem counts_in_special_group (x : List (Bool × Nat × Nat)) (v : Bool) :
 some (qualifiedMember x)=some v ↔
 (v=true ↔ x.length=3 ∧ ∀ y∈x, y.1 ∧ 0<y.2.1 ∧ 5*y.2.2≥4*y.2.1) := by
 rw [Option.some.injEq,Eq.comm,Bool.eq_iff_iff]
 simp [qualifiedMember,largeLessor]
def leases (n : Nat) : Lessor :=
 ⟨true,true,false,6000000,2500000,1500000,n,true,List.replicate 3 ⟨3,5,1200000⟩,true⟩
end TaxLaw.BarrierLaw
