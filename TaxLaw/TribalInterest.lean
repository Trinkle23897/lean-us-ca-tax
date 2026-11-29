import TaxLaw.TribalRoute
namespace TaxLaw.Tribal
open Lean
def tests103 (privateActivity qualified arbitrage registered : Bool) : List (Nat × Option Bool) :=
  [(2,some (privateActivity && !qualified)),(3,some arbitrage),(4,some (!registered))]

theorem independent_exceptions (b : Alt.Bond) :
    Lists.read (.logic .barsAny) [2,3,4]
        ⟨some true,.checks (tests103 (Alt.isPrivate b.uses) (Alt.privateQualified b) b.arbitrage b.meets149)⟩
      = .resolved (.test .exceptionApplies) ↔ Alt.bars103 b := by
  unfold Alt.bars103
  cases Alt.isPrivate b.uses <;> cases Alt.privateQualified b <;>
    cases b.arbitrage <;> cases b.meets149 <;> decide +kernel

def original (b : Alt.Bond) := b.original.getD b.current

def privateSmallInterest (x : Financing) (t : Nat) : Option Bool :=
  let b := x.obligation
  if !x.applicable147 || b.arbitrage || !b.meets149 || !x.factory.any (·.remaining144Satisfied)
    then some false else continuing (original b) t x.priorTests

def right103 (x : Financing) (t : Nat) : Option Bool :=
  match route x with
  | .review | .notEligibleIssuer => none
  | .barred => some false
  | .development => some true
  | .publicEssential | .specialPublic => some (!x.obligation.arbitrage && x.obligation.meets149)
  | .specialPrivate => privateSmallInterest x t

theorem qualified_not_sufficient (x : Financing) (t : Nat)
    (branch : route x = .specialPrivate) :
    right103 x t = some true ↔ x.applicable147 ∧ ¬x.obligation.arbitrage ∧ x.obligation.meets149 ∧
      x.factory.any (·.remaining144Satisfied) ∧ continuing (original x.obligation) t x.priorTests = some true := by
  simp only [right103,branch,privateSmallInterest,Bool.or_eq_true]; grind

theorem arbitrage (x : Financing) (t : Nat) (bad : x.obligation.arbitrage || !x.obligation.meets149) :
    right103 x t ≠ some true := by
  have k : development x = false := by
    cases d : x.development <;>
      simp [development,d,approved,hypothetical,Alt.exempt103,Alt.bars103] <;> grind
  have r : route x ≠ .development := by unfold route; rw [k]; grind
  cases e : route x <;> simp_all [right103,privateSmallInterest] <;> grind

-- A private activity classification may be imposed by §7871(c)(3)(C)
-- even if the ordinary business and loan tests were negative.
def pref (x : Financing) (exempt : Bool) :=
  let b := x.obligation
  let evaluated := if treatedSmall x then {b with purpose := .smallIssue} else b
  if exempt && treatedPrivate x && !Alt.exception57 evaluated then b.interest-b.minimumOnlyDeduction else 0

theorem preference_limited (x : Financing) (yes : Bool) :
    pref x yes ≤ (if yes then x.obligation.interest else 0) ∧
    (0 < pref x yes → treatedPrivate x = true) := by
  cases yes <;> simp [pref]; grind
end TaxLaw.Tribal
