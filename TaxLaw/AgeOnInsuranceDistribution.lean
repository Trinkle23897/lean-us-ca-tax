import TaxLaw.OrderingPolicyReceipts
namespace TaxLaw.DefinitionLaw
open Lean
open California (Date)
structure Taking where
 born : Date
 paid : Date
 attributedToDisability72m7 : Bool
 qualifyingLevelLifetimeSeries : Bool
 deriving Repr,ToJson,FromJson
def threshold59 (w : Taking) := ISO.afterMonths w.born 714
def applicableDate (w : Taking) :=
 w.born.valid && w.paid.valid && w.paid.year==2025 && w.born.stamp≤w.paid.stamp &&
 (threshold59 w).valid && (ISO.afterMonths w.born 708).valid && !(w.born.month==1 && w.born.day==1)
def earlyMeasure (w : Taking) (n : Nat) : ReceiptsLaw.EarlyContract :=
 ⟨true,n,decide ((threshold59 w).stamp≤w.paid.stamp),w.attributedToDisability72m7,
    w.qualifyingLevelLifetimeSeries,false,false,false,false,false,false,false,false⟩
def surcharge (ca : Bool) (w : Taking) (mec : Bool) (n : Nat) :=
 if mec then (ReceiptsLaw.addition72 ca (earlyMeasure w n)+500)/1000 else 0
def Early (w : Taking) := w.paid.stamp < (threshold59 w).stamp ∧
   ¬w.attributedToDisability72m7 ∧ ¬w.qualifyingLevelLifetimeSeries
theorem additional_on_taxable_mec_only (ca : Bool) (w : Taking) (mec : Bool) (n : Nat) :
  (mec ∧ Early w → surcharge ca w mec n=(if ca then (n+20)/40 else (n+5)/10)) ∧
  (¬(mec ∧ Early w) → surcharge ca w mec n=0) := by
 have iff : ReceiptsLaw.Penalized (earlyMeasure w n) ↔ Early w := by
   simp [ReceiptsLaw.Penalized,earlyMeasure,Early]
 have add:=(ReceiptsLaw.exclusive_contract ca (earlyMeasure w n) _).mp rfl
 rw [iff] at add
 have tax : (earlyMeasure w n).taxable=n:=rfl
 rw [tax] at add
 unfold surcharge
 cases ca <;>cases mec <;> simp_all <;>grind
def whenTaken (d : Nat) : Taking := ⟨⟨1966,3,8⟩,⟨2025,9,d⟩,false,false⟩
theorem birthday_ends_penalty :
 surcharge false (whenTaken 7) true 8400=840 ∧ surcharge true (whenTaken 7) true 8400=210 ∧
 surcharge false (whenTaken 8) true 8400=0 ∧ surcharge true (whenTaken 8) true 8400=0 := by decide +kernel
end TaxLaw.DefinitionLaw
