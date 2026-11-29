import TaxLaw.TeacherReturn
namespace TaxLaw.OrdinaryBase
open Lean
open Definitions
deriving instance Repr,ToJson,FromJson for Artist,Reimbursement,Cost,Definitions.Line
-- Keys identify distinct employers, not different pay periods.
def perEmployer (pay : List (Nat × Nat)) (id : Nat) :=
  ((pay.filter fun p => p.1 == id).map Prod.snd).sum
def allArts (receipts : List (Nat × Nat)) (expenses : Nat)
    (jointInclBothWithoutArts : Int) (married apart joint : Bool) : Artist :=
  let subjects := (receipts.map Prod.fst).eraseDups
  ⟨subjects.map (perEmployer receipts),(receipts.map Prod.snd).sum,expenses,
    jointInclBothWithoutArts,married,apart,joint⟩
theorem distinct_employers (id a b expenses : Nat) (agi : Int) :
    performing (allArts [(id,a),(id,b)] expenses agi false false false) = false := by
  have g : [id,id].eraseDups = [id] := by simp [List.eraseDups,List.eraseDupsBy,List.eraseDupsBy.loop]
  simp only [performing,allArts,List.map_cons,List.map_nil,g]
  grind
def spouseArt (x : Artist) (agi : Int) :=
  adjustment x.expenses162 (.performingArts {x with
      married7703a := true,joint6013 := true,jointAGIWithoutThisCategory := agi})
def pairedArtists (one two : Artist) (agi : Int) := spouseArt one agi + spouseArt two agi
theorem joint_income_separate_work (one two : Artist) (agi : Int) :
    (agi > 16000 → pairedArtists one two agi = 0) ∧
    ((one.artsPayAggregatedByDistinctEmployer.filter (· ≥ 200)).length < 2 →
      pairedArtists one two agi = spouseArt two agi) := by
  simp only [pairedArtists,spouseArt,adjustment,performing]; grind
theorem fee_and_reserve (costs distance rate : Nat) :
    (adjustment costs (.reserveComponent distance rate) > 0 ↔
        distance > 1000 ∧ rate > 0 ∧ costs > 0) ∧
    adjustment costs (.stateLocalOfficial false) = 0 ∧
    adjustment costs (.stateLocalOfficial true) = costs := by
  simp [adjustment]; grind
theorem third_party (p : Reimbursement) (n : Nat) :
    adjustment n (.reimbursement {p with thirdPartyPays := true}) =
       adjustment n (.reimbursement {p with thirdPartyPays := false}) ∧
    (0 < adjustment n (.reimbursement p) ↔ n > 0 ∧
       p.connectionToEmployeeServicesPartVI ∧ p.arrangementWithEmployer ∧
       (p.requiresSubstantiation ∨ p.regulations274dWaiveForPortion) ∧ !p.rightToKeepExcess) := by
   simp [adjustment,accountable]; grind
end TaxLaw.OrdinaryBase
