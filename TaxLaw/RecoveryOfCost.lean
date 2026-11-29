import TaxLaw.DealerInvestments
import TaxLaw.RecoveredBasis
namespace TaxLaw.AssetCharacterLaw
open Lean
open Markets (Conveyance Depreciable Deducted)
deriving instance Repr,ToJson,FromJson for Conveyance,Depreciable

/-- Separate fractions first where (a)(3)(C) applies only to
    part of the property. The new limb is §168(n)(2) as enacted
    in 2025, including service and construction date requirements. -/
structure Machinery where
 everDepreciable167 : Bool
 personal : Bool
 tangibleNonbuildingBasisReflectsIntegralResearchOrBulkUse : Bool
 realPropertyQualifiedAmortization : Bool
 singlePurpose168i13 : Bool
 nonbuildingPetroleumStorage : Bool
 railroadGradeOrTunnel : Bool
 qualifiedProduction168n : Bool
 deriving Repr,ToJson,FromJson
def previously (x : Machinery) :=
  x.personal || x.tangibleNonbuildingBasisReflectsIntegralResearchOrBulkUse ||
  x.realPropertyQualifiedAmortization || x.singlePurpose168i13 || x.nonbuildingPetroleumStorage ||
  x.railroadGradeOrTunnel
def machinery (current : Bool) (x : Machinery) :=
 x.everDepreciable167 && (previously x || (current && x.qualifiedProduction168n))

theorem additional_limb (b : Bool) (x : Machinery) (v : Bool) :
 some (machinery b x)=some v ↔ (v=true ↔
   x.everDepreciable167 ∧ (previously x ∨ (b ∧ x.qualifiedProduction168n))) := by
 cases v <;>simp [machinery]
theorem change_in_2025 (x : Machinery) :
 machinery true x ≠ machinery false x ↔
    x.everDepreciable167 ∧ x.qualifiedProduction168n ∧ ¬previously x := by
 simp [machinery];grind
def production : Machinery := ⟨true,false,false,false,false,false,false,true⟩

def recapture (p : Depreciable) := if p.section1245 then Markets.after1245 p else 0
def RecaptureLaw (n v : Nat) (t : Conveyance) :=
 v≤n ∧
   match t with
   | .full => v=n
   | .gift => v=0
   | .death income => v=if income then n else 0
   | .carry332_351_361_721_731 g exempt business =>
       v=if exempt && !business then n else min n g
   | .replaced1031_1033 g other => v=min n (g+other)

theorem recover (n v : Nat) (t : Conveyance) :
 Markets.ordinary1245 n t=v ↔ RecaptureLaw n v t := by
 unfold RecaptureLaw

 cases t with
 | death b => cases b <;>simp [Markets.ordinary1245] <;>omega
 | carry332_351_361_721_731 g e b => cases e <;>cases b <;>simp [Markets.ordinary1245] <;>omega
 | _ => simp [Markets.ordinary1245];omega

theorem ordinary_first (p : Depreciable) (v : Nat) :
 some (recapture p)=some v ↔
 (¬p.section1245 ∧ v=0) ∨ (p.section1245 ∧ RecaptureLaw
   (min (p.realizedOrOtherDispositionFMV-p.adjustedBasis) (p.periods.map Markets.addBack).sum) v p.transfer) := by
 cases a:p.section1245
 · simp [recapture,a];omega
 · simp [recapture,a,Markets.after1245,Markets.tentative1245,Markets.only_recovery,recover]
def machine : Depreciable :=
 ⟨true,[⟨9900,7100,true,false⟩,⟨1100,900,false,false⟩],7000,22000,.full⟩

/-- Partnership distribution, carry only previously unrecovered
    amounts. No automatic second §751(b) recapture. -/
def received (x : Nat × Nat × Nat) :=
 if x.2.1>x.1 then none else some (x.1-x.2.1+x.2.2)
theorem after_partnership (x : Nat × Nat × Nat) (v : Nat) :
 received x=some v ↔ v≥x.2.2 ∧ v+x.2.1=x.1+x.2.2 := by
 simp [received];omega
end TaxLaw.AssetCharacterLaw
