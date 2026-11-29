import TaxLaw.TrustArrears
import TaxLaw.ReadingGroup
namespace TaxLaw.FiduciaryLaw
open Lean
open California.Enterprise (Factor)
open TrustIncome (Situs Division)

/-- Amounts rounded as individual Schedule G lines. For the number
    of noncontingent beneficiaries use equal interests, or a verified
    weighting under §17744. An empty beneficiary class contributes zero. -/
def share (f : Factor) (n : Nat) := DRD.ratio f.here f.total n

theorem share_bound (f : Factor) (ok : f.here≤f.total) (n : Nat) : share f n≤n := by
  unfold share DRD.ratio
  split
  · exact Nat.zero_le n
  · rename_i h
    have pos : 0<f.total := by simp at h;omega
    have top := Nat.mul_le_mul_right n ok
    apply Nat.lt_succ_iff.mp
    rw [Nat.div_lt_iff_lt_mul pos,Nat.succ_mul,Nat.mul_comm n f.total]
    omega

theorem share_as_printed (f : Factor) (n : Nat) :
    (share f n : Int) = California.nearest ((n:Int)*f.here) f.total := by
  unfold share DRD.ratio California.nearest
  by_cases k : f.total=0
  · simp [k]
  · simp [k,Nat.mul_comm]

def ResidentSitus (p : Situs) :=
  p.situsTrusteeAndInterestWeightsReviewed ∧
    (p.estate ∨ p.trusteeCounts.total>0 ∧ p.trusteeCounts.here≤p.trusteeCounts.total ∧
      p.noncontingentBeneficialInterests.here≤p.noncontingentBeneficialInterests.total)

theorem amounts_reconcile (p : Situs) (h : ResidentSitus p) (t : ¬p.estate) :
    California.Fiduciary.allocateTrust p.inState p.outsideState p.trusteeCounts
      p.noncontingentBeneficialInterests = some (TrustIncome.taxedHere p : Int) := by
  obtain ⟨a,b,c⟩ := h.2.resolve_left t
  have u : TrustIncome.first p ≤ p.outsideState := share_bound p.trusteeCounts b _
  have m := share_as_printed p.trusteeCounts p.outsideState
  have n := share_as_printed p.noncontingentBeneficialInterests (p.outsideState-TrustIncome.first p)
  change (TrustIncome.first p : Int)=_ at m
  change (TrustIncome.second p : Int)=_ at n
  have d : ((p.outsideState-TrustIncome.first p : Nat): Int)=
     (p.outsideState : Int)-TrustIncome.first p := by omega
  rw [d] at n
  by_cases z : p.noncontingentBeneficialInterests.total=0
  · have nil : TrustIncome.second p=0 := by simp [TrustIncome.second,DRD.ratio,z]
    simp [California.Fiduciary.allocateTrust,TrustIncome.taxedHere,t, nil,←m,z];grind
  · simp [California.Fiduciary.allocateTrust,TrustIncome.taxedHere,t,←m,←n,z];grind
end TaxLaw.FiduciaryLaw
