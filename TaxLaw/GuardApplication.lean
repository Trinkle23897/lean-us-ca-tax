import TaxLaw.ConditionTerms
import TaxLaw.PrintedEffect
namespace TaxLaw.Conditional
open Lean
open Quoted

def finding (r : Finding) := Quoted.Result.resolved (.implication r)
def given (v : Bool) : Quoted.Facts := .implication ⟨true,.aboutConsequence,some v⟩
def implied (v : Bool) := finding (if v then .follows else .notDetermined)
def required (v : Bool) := finding (if v then .notDetermined else .ruledOut)
def determined (v : Bool) := finding (if v then .follows else .ruledOut)

theorem apply_gate (r : Rule) (v : Bool) (valid : r.valid) :
    interpret (.implication r) (some true) (given v) =
      finding (infer r.form.link .aboutConsequence v) := by
  simp [interpret,Piece.valid,valid,given,Quoted.decideLocal,decideLocal,finding]

theorem scope_open (r : Rule) (q : Question) (known : Option Bool) :
    interpret (.implication r) none (.implication ⟨true,q,known⟩) = .review ∧
    interpret (.implication r) (some true) (.implication ⟨false,q,known⟩) = .review ∧
    interpret (.implication r) (some true) (.implication ⟨true,q,none⟩) = .review := by
  simp [interpret,Quoted.decideLocal,decideLocal]

theorem consequences (r : Rule) (valid : r.valid) (v : Bool) :
    interpret (.implication r) (some true) (given v) =
      match r.form.link with
      | .equivalent => determined v
      | .sufficient => implied v
      | .necessary => required v
      | .unlessCondition => implied (!v) := by
  rw [apply_gate r v valid]
  cases r.form.link <;> cases v <;> rfl
end TaxLaw.Conditional
