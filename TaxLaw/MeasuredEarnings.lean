import TaxLaw.DeductionChoices
namespace TaxLaw.ParentLaw
open Lean
open Definitions
deriving instance Repr,ToJson,FromJson for Source,Receipt61,Trade
deriving instance Repr,ToJson,FromJson for Artist,Reimbursement,Activity,Facility,Instructor,Cost,Line
-- Amounts which are legally income and any exclusions are established
-- under the law of the chosen jurisdiction. §61(a) is open ended.
def grossIncome (items : List Receipt61) : Option Nat :=
  if items.all (fun i => i.exclusionByOtherProvision ≤ i.amount) then
    some (items.map included).sum else none
theorem including_unlisted (items : List Receipt61) (n : Nat) :
   grossIncome items = some n ↔ (∀ i ∈ items, i.exclusionByOtherProvision ≤ i.amount) ∧
     n = (items.map (fun i => if i.incomeEstablished then i.amount-i.exclusionByOtherProvision else 0)).sum := by
  unfold grossIncome included
  simp;grind

-- Qualified costs are after underlying limitations and allocations.
-- A §223 amount requires a separate CA adjustment. Never assume that
-- a deduction classified by §62 is itself allowable.
def disapplied : Cost → Bool
 | .classroom _ => true
 | .proceeding x => category21 x.kind
 | .hsa223 => true
 | _ => false
structure Earnings where
  gross : Int
  items : List Line
  underlyingAmountsAdjustedForChosenJurisdiction : Bool
  deriving Repr,ToJson,FromJson
def taken (ca : Bool) (p : Line) :=
  if ca && disapplied p.basis then 0 else adjustment p.allowable p.basis
def withAdjustments (ca : Bool) (x : Earnings) : Option Int :=
  if x.underlyingAmountsAdjustedForChosenJurisdiction && decide (x.items.map Line.itemKey).Nodup then
     some (x.gross-(x.items.map (taken ca)).sum) else none
theorem net_after_adjustments (ca : Bool) (x : Earnings) (z : Int) :
   withAdjustments ca x = some z ↔ x.underlyingAmountsAdjustedForChosenJurisdiction ∧
     (x.items.map Line.itemKey).Nodup ∧ z+(x.items.map (taken ca)).sum = x.gross := by
  simp [withAdjustments]; grind
theorem familiar_amount (x : Earnings) (ok : x.underlyingAmountsAdjustedForChosenJurisdiction) :
    withAdjustments false x = adjusted x.gross x.items := by
   have h : taken false = fun p => adjustment p.allowable p.basis := rfl
   simp [withAdjustments,ok,adjusted,h]

theorem ordinary_character (gain : Bool) (t : Trade) (v : Bool) :
    some (recognizedOrdinary gain t) = some v ↔ (v = true ↔
    t.saleOrExchange ∧ (if gain then t.realized > 0 else t.realized < 0) ∧
      (t.otherLawMakesOrdinary ∨ (¬t.capitalAsset ∧ (gain → ¬ t.under1231b)))) := by
  cases gain <;> simp [recognizedOrdinary] <;> grind
def classroomCosts : Earnings := ⟨82100,[⟨1,.classroom
  ⟨.teacherInstructorCounselorPrincipalAide,.stateRecognizedK12,940,120,270,0,40⟩,350⟩],true⟩
end TaxLaw.ParentLaw
