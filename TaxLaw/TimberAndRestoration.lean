import TaxLaw.FacilityAmortizationMonths
namespace TaxLaw.ExpenseLaw
open Lean
open Improvement (Timber Cleanup)
deriving instance Repr, ToJson, FromJson for Timber, Cleanup

/-- Net cost excludes government cost-sharing only to the
    extent the reimbursements are not included in income.
    Limit applies per qualified property. Groups and flow-through
    entities enter the otherwise used portion of the limit. -/
def trees (ca : Bool) (t : Timber) :=
 if t.qualifiedCommercialTimberUS && (!ca || t.inCalifornia) then
     some (Improvement.forestAmount t) else none

def AvailableNow (t : Timber) :=
 let cap := if t.trust then 0 else if t.marriedSeparate then 5000 else 10000
 if t.expensesElected then min (cap-t.allocationUsedByOthers) t.netOfUntaxedReimbursements else 0

def FirstSix (t : Timber) (v : Nat × Nat) :=
 let first := AvailableNow t
 let deferred := t.netOfUntaxedReimbursements-first
 v.1+v.2=t.netOfUntaxedReimbursements ∧
    (t.amortizationElected → v.1 = first + (deferred*6+42)/84) ∧
    (¬t.amortizationElected → v.1=first)

theorem separate_parcel_limit (ca : Bool) (t : Timber) (v : Nat × Nat) :
   trees ca t=some v ↔ t.qualifiedCommercialTimberUS ∧ (ca → t.inCalifornia) ∧ FirstSix t v := by
  have same : Improvement.forestNow t = AvailableNow t := by
    simp [Improvement.forestNow,AvailableNow,Nat.min_comm]
  have fit : AvailableNow t≤t.netOfUntaxedReimbursements := by unfold AvailableNow;grind
  obtain ⟨a,b⟩ := v
  cases h : t.amortizationElected <;>
    simp [trees,Improvement.forestAmount,same,h,FirstSix,Research.recognized] <;> grind

/-- Calendar years. Pre-1998 treatment reserved. No
    separate California election. Eligible capital cost nets
    the §198(b)(2) property exclusion. -/
def cleanup198 (ca : Bool) (x : Cleanup) :=
 if x.year<1998 then none else some (Improvement.cleanup ca x)

def InTime (ca : Bool) (t : Cleanup) :=
 t.qualifiedSitePollutantAndCertificate ∧ t.federalElection ∧
 ((ca ∧ t.year<2004) ∨ (¬ca ∧ t.year≤2011))

theorem distinct_sunset (ca : Bool) (t : Cleanup) (v : Nat) :
  cleanup198 ca t=some v ↔ t.year≥1998 ∧
     (InTime ca t → v=t.qualifiedCost) ∧ (¬InTime ca t → v=0) := by
  simp [cleanup198,Improvement.cleanup,InTime];grind

theorem remediation_expired_both (t : Cleanup) (after : t.year≥2012) :
     cleanup198 false t=some 0 ∧ cleanup198 true t=some 0 := by
   simp [cleanup198,Improvement.expired t after];omega

def woodlot (here : Bool) : Timber := ⟨true,here,24000,false,false,true,true,0⟩
def cleanupIn (year : Nat) : Cleanup := ⟨year,true,true,35000⟩
end TaxLaw.ExpenseLaw
