import TaxLaw.SmallShares
namespace TaxLaw.DamageLaw
open Lean
-- 26 CFR 1.1244(c)-2. A modern, homogeneous issuance, no
-- pre-November 1978 capital. Distributions never reduce receipts.
structure PaidIn where
 cashForStockCapitalAndSurplus : Nat
 gainBasisPropertyWhenReceived : Nat
 liabilitySubjectToOrAssumed : Nat
 deriving Repr,FromJson,ToJson
def received (x : PaidIn) :=
 (x.cashForStockCapitalAndSurplus : Int)+x.gainBasisPropertyWhenReceived-x.liabilitySubjectToOrAssumed
theorem net_of_debt (x : PaidIn) (v : Int) :
 some (received x)=some v ↔ v+x.liabilitySubjectToOrAssumed=
 (x.cashForStockCapitalAndSurplus : Int)+x.gainBasisPropertyWhenReceived := by simp [received];omega
structure Designation where
 numberedCertificate : Bool
 identifyingNumbersEnteredByFifteenthOfThirdMonthAfterClose : Bool
 writtenIdentificationOnIssuance : Bool
 considerationForAllDesignatedShares : Nat
 thisLotDesignated : Bool
 deriving Repr,FromJson,ToJson
def identified (x : Designation) :=
 if x.numberedCertificate then x.identifyingNumbersEnteredByFifteenthOfThirdMonthAfterClose
 else x.writtenIdentificationOnIssuance
structure CapitalIssue where
 receiptsBeforeIssueYear : Nat
 allReceiptsInIssueYear : Nat
 designation : Option Designation
 deriving Repr,FromJson,ToJson
def leftAtIssue (s : CapitalIssue) := 1000000-s.receiptsBeforeIssueYear
def designationValid (s : CapitalIssue) (d : Designation) :=
 d.considerationForAllDesignatedShares≤leftAtIssue s &&
 (!d.thisLotDesignated || d.considerationForAllDesignatedShares>0)
-- Reject an over-earmarked issue. Without a designation in the
-- transitional year the qualifying *loss* fraction is pro rata.
def portion (s : CapitalIssue) : Option (Nat × Nat) :=
 if s.allReceiptsInIssueYear=0 then none
 else if leftAtIssue s=0 then some (0,1)
 else if s.allReceiptsInIssueYear≤leftAtIssue s then some (1,1)
 else
   match s.designation.filter identified with
   | some d=>if designationValid s d then some (if d.thisLotDesignated then 1 else 0,1) else none
   | none=>some (leftAtIssue s,s.allReceiptsInIssueYear)
def Allocation (s : CapitalIssue) (v : Nat × Nat) : Prop :=
 s.allReceiptsInIssueYear>0 ∧
 (if s.receiptsBeforeIssueYear≥1000000 then v=(0,1)
  else if s.receiptsBeforeIssueYear+s.allReceiptsInIssueYear≤1000000 then v=(1,1)
  else match s.designation.filter identified with
       | none=> v.1+s.receiptsBeforeIssueYear=1000000 ∧ v.2=s.allReceiptsInIssueYear
       | some d=>designationValid s d ∧ v=(if d.thisLotDesignated then 1 else 0,1))
theorem transition_lot (s : CapitalIssue) (v : Nat × Nat) :
 portion s=some v ↔ Allocation s v := by
 unfold portion Allocation
 generalize s.designation.filter identified=g
 rcases v with ⟨a,b⟩;cases g <;>simp [leftAtIssue] <;>grind
theorem allocation_positive (s : CapitalIssue) (v : Nat × Nat) (h : portion s=some v) :
 0<v.2 ∧ v.1≤v.2 := by
 rw [transition_lot] at h
 unfold Allocation at h
 generalize s.designation.filter identified=g at h
 cases g <;> simp at h <;>grind
def regIssue (chosen : Option Bool) : CapitalIssue :=
 ⟨0,1250000,chosen.map fun d=>⟨true,true,false,1000000,d⟩⟩
theorem examples_of_transition :
 portion (regIssue (some true))=some (1,1) ∧ portion (regIssue (some false))=some (0,1) ∧
 portion (regIssue none)=some (1000000,1250000) := by decide +kernel
end TaxLaw.DamageLaw
