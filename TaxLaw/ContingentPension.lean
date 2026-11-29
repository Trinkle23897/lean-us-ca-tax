import TaxLaw.ThreeStateEvents
import TaxLaw.PublicServicePay
namespace TaxLaw.ProtectedLaw
open Lean
open Uniform
deriving instance Repr,ToJson,FromJson for Claimed,Guard,Hazard,Rank,Uniform.Combat,Uniform.Allowance,Volunteer
def retainer122 (x : Retainer) :=
 if x.uniformMemberOrFormer && x.recoveredEarlier≤x.pre1966Reductions+x.deposits1438Or1452d
 then some (reduced x) else none
theorem cost_ceiling (x : Retainer) (v : Nat × Pension.Recovery) :
 retainer122 x=some v ↔ x.uniformMemberOrFormer ∧
 v.1=x.chapter73Reduction+v.2.used ∧
 v.2.used+v.2.included=x.remainingOtherwiseTaxable ∧
 v.2.used+v.2.balance+x.recoveredEarlier=x.pre1966Reductions+x.deposits1438Or1452d ∧
 (v.2.included=0 ∨ v.2.balance=0) := by
 rcases v with ⟨a,⟨b,c,d⟩⟩
 simp [retainer122,unrecovered,reduced,Pension.recover];grind
def PensionClass (s : Bool) (k : Uniform.Source) : Prop :=
 match k with
 | .uniform a paid => ¬s ∧ paid ∧ (a=.armedForces ∨ a=.federalGuard true ∨
                              a=.publicHealthCommissioned ∨ a=.noaaCommissioned)
 | .survivor p b => s ∧ p ∧ b
theorem military_service (s : Bool) (k : Uniform.Source) :
 Uniform.eligible s k=true ↔ PensionClass s k := by
 cases k with
 | uniform a p => cases a <;> simp [Uniform.eligible,PensionClass,uniformed] <;> grind
 | survivor p b => simp [Uniform.eligible,PensionClass];grind
def qualifiedPay (s : Bool) (x : Claimed) :=
 if active s x then some (excluded x,(20301201:Nat)) else none
theorem beneficiary_and_agi (s : Bool) (x : Claimed) (v : Nat × Nat) :
 qualifiedPay s x=some v ↔
 x.year≥2025 ∧ x.year≤2029 ∧ PensionClass s x.source ∧ v.2=20301201 ∧
 (if x.federalAGI≤(if x.filing=.mfj ∨ x.filing=.qss then 250000 else 125000)
 then v.1=min x.taxablePay 20000 else v.1=0) := by
 rw [← military_service]
 rcases v with ⟨u,d⟩; simp [qualifiedPay,active,excluded,over,capped,threshold];grind

def guardOnDuty (x : Guard) :=
 if x.year≥2005 && x.chapter850DeathOnDutyGuardOrNavalMilitia && x.survivingSpouseOrDesignee
 then some x.amount else none
theorem guard_beneficiary (x : Guard) (v : Nat) :
 guardOnDuty x=some v ↔ x.survivingSpouseOrDesignee ∧ x.year≥2005 ∧
    x.chapter850DeathOnDutyGuardOrNavalMilitia ∧ v=x.amount := by
 simp [guardOnDuty];grind

def atThreshold (survivor : Bool) (n : Int) : Claimed :=
 let x:=if survivor then sbp 0 else retired 0
 ⟨2025,x.beforePay.base.household.filing,n,x.kind,x.pension⟩
end TaxLaw.ProtectedLaw
