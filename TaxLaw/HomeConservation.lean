import TaxLaw.PreservedLand
namespace TaxLaw.ExclusionLaw
open Lean
open Recovery
deriving instance Repr,ToJson,FromJson for Structure
-- Allocation first if payment covers both kinds of risk. Apply
-- Recovery.earthquake to structural seismic risk only. Subdivision
-- (b) also reaches damage to contents of residential property.
structure Mitigation where
  residential : Bool
  claim : Structure
  onContents : Nat
  deriving Repr,ToJson,FromJson
def insured (x : Mitigation) : Option Nat :=
 let q := x.claim
 if !q.began.valid || x.onContents>q.amount then none else
 if !x.residential || q.began.stamp<20150701 || !q.residentialMitigationOrEarthquakeAuthority ||
    !q.mitigationExpensesOrObligationsOfOwnerOrOccupant then some 0 else
 some (if earthquake q then q.amount else x.onContents)
theorem contents_and_structure (x : Mitigation) (v : Nat) :
 insured x = some v ↔
 x.claim.began.valid ∧ x.onContents≤x.claim.amount ∧
 (if x.residential ∧ x.claim.began.stamp≥20150701 ∧
      x.claim.residentialMitigationOrEarthquakeAuthority ∧
      x.claim.mitigationExpensesOrObligationsOfOwnerOrOccupant then
     v=x.onContents+(if x.claim.insurance10087a ∨ (x.claim.units≥2 ∧ x.claim.units≤10)
                        then x.claim.amount-x.onContents else 0)
   else v=0) := by
 simp [insured,earthquake];grind
def seismic (units : Nat) : Mitigation := ⟨true,⟨⟨2025,1,1⟩,true,true,false,units,4000⟩,900⟩

-- Device includes the ANSI, agency or statutory certification
-- where needed. Resolve the urinal installation test separately.
structure Effort where
 grant : Rebate
 installed : Bool
 deriving Repr,ToJson,FromJson
def Approved (e : Effort) (power : Bool) : Prop :=
 let g := e.grant
 g.incurredPurchaseOrInstall ∧
 if power then g.cecPUCOrSpecifiedPublicUtility ∧
   (g.device=.solar25600 ∨ g.device=.thermal25600 ∨ g.device=.electricWind ∨ g.device=.guidebookElectricFuelCell)
 else g.localWaterOrEnergyAgencyOrSupplierRebate ∧
   match g.device with
   | .closet ok n => ok ∧ n ≤ 1600
   | .urinal ok n => e.installed ∧ ok ∧ n ≤ 1000
   | .washer ok => ok
   | .recycleWaterNecessary13553Or13554 => True
   | _ => False
def qualifiesDevice (power : Bool) (e : Effort) :=
 if power then exempt e.grant else refund e.grant &&
    match e.grant.device with | .urinal _ _ => e.installed | _ => true
theorem listed_device (power : Bool) (e : Effort) : qualifiesDevice power e ↔ Approved e power := by
 cases power <;> cases h : e.grant.device <;>
  simp [qualifiesDevice,Approved,refund,exempt,waterDevice,powerDevice,h] <;> grind
-- Return supplier refund/price adjustment, income exclusion.
def installation (power : Bool) (e : Effort) :=
 let n := if qualifiesDevice power e then e.grant.dollars else 0
 if power then (0,n) else (n,0)
theorem distinct_consequences (power : Bool) (e : Effort) (v : Nat × Nat) :
 some (installation power e) = some v ↔ (if power then v.1=0 else v.2=0) ∧
   (Approved e power → v.1+v.2=e.grant.dollars) ∧ (¬Approved e power → v.1+v.2=0) := by
 have p := listed_device power e
 cases v;cases power <;> simp [installation] <;> grind
def fixture (n : Nat) : Effort := ⟨⟨true,true,true,.closet true n,680⟩,true⟩
def roof : Effort := ⟨⟨true,true,true,.solar25600,680⟩,true⟩
end TaxLaw.ExclusionLaw
