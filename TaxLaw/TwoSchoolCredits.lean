import TaxLaw.SchoolIdentification
namespace TaxLaw.ParentLaw
open Lean
open PersonalCredit TaxCode.Individual
deriving instance Repr,ToJson,FromJson for Credits8863
deriving instance ToJson for D.EduResult
def roundedPhase (joint : Bool) (magi credit : Int) : Int :=
  let width := if joint then 20000 else 10000
  let remaining := min width (max 0 (9*width-magi))
  (credit*remaining + width/2)/width
theorem exact_fraction (joint : Bool) (income c : Int) :
    D.eduPhaseStatute joint income c = roundedPhase joint income c := by
  unfold D.eduPhaseStatute D.eduLower D.eduRange roundedPhase roundDollar
  cases joint <;> simp <;> grind
def groupAward (x : Credits8863) (r : D.EduResult) : Prop :=
  let costs := prepareFees x
  let j := x.filing == .mfj
  let opportunity := roundedPhase j x.modified
    (costs.1.map (fun n => min 2000 (max 0 n) + (max 0 (min 4000 n - 2000) + 2) / 4)).sum
  let learning := roundedPhase j x.modified ((min 10000 (costs.2:Int) + 2)/5)
  x.eligibleClaimantResidentOrElectedAndNotClaimed ∧
  (x.students.map Student.key).eraseDups.length = x.students.length ∧
  (if x.filing = .mfs then r = ⟨0,0,0⟩ else
    r.llc = learning ∧ r.aotcRefundable+r.aotcNonrefundable = opportunity ∧
    r.aotcRefundable = (if x.barredRefundable then 0 else (2*opportunity+2)/5))
theorem per_student_and_return (x : Credits8863) (v : D.EduResult) :
    college x = some v ↔ groupAward x v := by
  have h : D.aotcPerStudent =
    (fun n => min 2000 (max 0 n) + (max 0 (min 4000 n - 2000) + 2) / 4) := by
    funext q
    unfold D.aotcPerStudent D.pctRound roundDollar D.pos; omega
  have l (n : Nat) : D.llcTentative n = (min 10000 (n:Int)+2)/5 := by
    unfold D.llcTentative D.pctRound roundDollar D.pos; omega
  have f (n : Int) : D.pctRound n 4000 = (2*n+2)/5 := by
    unfold D.pctRound roundDollar; omega
  cases v
  simp [groupAward,college,D.education2025,exact_fraction,D.aotcTentative,h,l,f]
  grind

def payingForCollege (modified : Nat) : Credits8863 :=
  let first := (semester 3 31).student
  let second := {first with key:=2,election:=.llc}
  ⟨.hoh,modified,true,false,⟨none,none,false,false⟩,[first,second]⟩
end TaxLaw.ParentLaw
