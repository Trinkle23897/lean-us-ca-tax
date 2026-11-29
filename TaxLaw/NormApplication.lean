import TaxLaw.NormWording
import TaxLaw.PhraseProof
namespace TaxLaw.Norms
open Lean
def conveyed (trigger actual : Option Bool) (election : Option Bool := none) : Quoted.Facts :=
  .directive ⟨true,trigger,actual,election⟩
def conclusion (f : Force) (link : Conditional.Link) (condition actual : Option Bool) : Quoted.Result :=
  .resolved (.directive (report f (candidates f link condition) actual))
theorem consequence (r : Rule) (t v k : Option Bool) (f : Force)
    (ok : r.valid) (chosen : k = if r.election then some true else none)
    (ordinary : r.guard = .plain → t = none)
    (nature : force r.quantifier r.operator = some f) :
    Quoted.interpret (.directive r) (some true) (conveyed t v k) =
      conclusion f r.guard.link (if r.guard == .plain then some true else t) v := by
  have conditions : ready r ⟨true,t,v,k⟩ := by
    simp [ready,chosen]; grind
  simp [Quoted.interpret,Quoted.Piece.valid,ok,conveyed,Quoted.decideLocal,decideLocal,
        conditions,nature,conclusion,localReport,predicateEvidence]

def yesEntry (f : Force) (b : Bool) : Quoted.Result :=
  .resolved (.directive (report f (if b then candidates f .sufficient (some true) else domain f) none))
theorem sufficient_effect (r : Rule) (g : Guard) (b : Bool) (f : Force)
    (ok : r.valid) (gr : r.guard = g) (active : g ≠ .plain)
    (link : g.link = .sufficient) (eff : force r.quantifier r.operator = some f)
    (standard : r.election = false) :
    Quoted.interpret (.directive r) (some true) (conveyed (some b) none) = yesEntry f b := by
  rw [consequence r _ _ _ f ok (by simp [standard]) (by grind) eff]
  cases b <;> simp [conclusion,gr,active,link,yesEntry,(unless_and_only_if f).2.2]
theorem excepted_effect (r : Rule) (g : Guard) (b : Bool) (f : Force)
    (ok : r.valid) (gr : r.guard = g) (active : g ≠ .plain)
    (link : g.link = .unlessCondition) (eff : force r.quantifier r.operator = some f)
    (standard : r.election = false) :
    Quoted.interpret (.directive r) (some true) (conveyed (some b) none) = yesEntry f (!b) := by
  rw [consequence r _ _ _ f ok (by simp [standard]) (by grind) eff]
  simp only [gr,link,beq_iff_eq,active,ite_false,conclusion,yesEntry]
  cases f <;> cases b <;> rfl

theorem legal_finding (r : Rule) (ok : r.valid) (standard : r.election = false)
    (plain : r.guard = .plain) (f : Force) (eff : force r.quantifier r.operator = some f) :
    Quoted.interpret (.directive r) (some true) (conveyed none none) = yesEntry f true := by
  rw [consequence r _ _ _ f ok (by simp [standard]) (by simp) eff,plain]; rfl
end TaxLaw.Norms
