import TaxLaw.PriorityFranchise
namespace TaxLaw.Priority
open Lean
open Quoted

open Franchise
open California.Enterprise

def netCal (gross deductions1 deductions2 : Nat) : Int :=
  (gross:Int)-deductions1-deductions2

theorem actual_loss (m : Military) (g d e : Nat) (y : Nat) :
    let facts := {m with net24341 := netCal g d e}
    interpret corpLoss (some true) (given corpLossAt .satisfiesCitedDescription (decide (d+e > g))) =
      found (.meetsCitedCriterion (decide (d+e > g))) ∧
    (deployment y facts ↔
      2020 ≤ y ∧ y < 2030 ∧ m.soleOwnerActiveDeploymentUnderCombatOrDomesticDefenseOrder ∧
        ¬m.trainingOrProcessingOnly ∧ ¬m.permanentStationChange ∧
          m.totalCAIncome ≤ 250000 ∧ (d+e > g ∨ m.stopped)) := by
  refine ⟨choose corpLossAt .definedBy false "Section 24341" _ (by decide),?_⟩
  simp [deployment,netCal]; grind

theorem defense_exception (a : Corp.Activities) (d : Bool) (m : Military) (s : Special)
    (mil : s.military = some m) (serving : deployment 2025 m) :
    interpret callUp (some true) (given callUpAt .conflictOnPoint true) =
      found .currentControlsOnConflict ∧ floor2025 a d s = 0 ∧
    deployment 2030 m = false := by
  refine ⟨choose callUpAt .despite true "subdivision (a)" true (by decide),?_,?_⟩
  · simp [floor2025,mil,serving]
  · simp [deployment]

-- Adding one covered QSub costs exactly 800 irrespective of
-- credits or the parent's minimum. Never assess a second
-- ordinary income tax on the same QSub income.
theorem subsidiary_exception (q : SmallFirm.Subsidiary) (s : SCorporation)
    (ignored : SmallFirm.ignored q) (taxed : q.incorporatedQualifiedOrActiveHere) :
    interpret sSubsidiary (some true) (given sSubsidiaryAt .satisfiesCitedDescription true) =
      found (.meetsCitedCriterion true) ∧
    interpret subTax (some true) (given subTaxAt .exceptionAltersCurrentRule true) =
      found .useReferencedException ∧
    SmallFirm.forParent q = (true,800) ∧
    sCorporate {s with taxableQSubs := s.taxableQSubs + 1} = sCorporate s + 800 := by
  refine ⟨choose sSubsidiaryAt .definedBy false "Section 1361(b)(3) of the Internal Revenue Code" true (by decide),
    choose subTaxAt .exceptFor false "subparagraph (B)" true (by decide),?_,?_⟩
  · simp [SmallFirm.forParent,ignored,taxed]
  · simp only [sCorporate]
    omega

theorem parent_sum (qs : List SmallFirm.Subsidiary) :
    (qs.map (fun q => (SmallFirm.forParent q).2)).sum =
    800*(qs.filter (fun q => SmallFirm.ignored q && q.incorporatedQualifiedOrActiveHere)).length := by
  induction qs with
  | nil => rfl
  | cons h t ih =>
    simp only [List.map_cons,List.sum_cons,List.filter_cons]
    rw [ih]
    by_cases k : SmallFirm.ignored h && h.incorporatedQualifiedOrActiveHere <;>
      simp [SmallFirm.forParent,k] <;> omega

-- General CA §24416 losses only. No cross-use of old C-year
-- losses against regular S income. Special taxes test C losses
-- separately (§1374 and R&TC §23809). Denial under the pause
-- affects only an otherwise eligible S-year lot.
def sOperating (sYear : Bool) (a : Loss.Assessment) : Nat × Nat :=
  if sYear then Loss.yearsAndEffect a else (0,0)

theorem same_class (sYear : Bool) (a : Loss.Assessment) :
    interpret oldLoss (some true)
      (given oldLossAt .exceptionAltersCurrentRule sYear) =
      found (if sYear then .useReferencedException else .noDisplacement) ∧
    (¬sYear → sOperating sYear a = (0,0)) ∧
    ((sOperating sYear a).1 > 0 ↔ sYear ∧ ¬Loss.denial a ∧ a.otherwiseAbsorbable > 0) ∧
    (sYear → Loss.denial a → sOperating sYear a = (0,Loss.additional a)) := by
  refine ⟨choose oldLossAt .exceptFor false "paragraph (1)" _ (by decide),?_⟩
  cases sYear <;> cases h : Loss.denial a <;> simp [sOperating,Loss.yearsAndEffect,h]
end TaxLaw.Priority
