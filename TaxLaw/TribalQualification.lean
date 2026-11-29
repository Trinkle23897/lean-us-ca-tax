import TaxLaw.TribalFactory
import TaxLaw.ListedRule
namespace TaxLaw.Tribal
open Lean
open Lists

def parts (g : Government) (b : Alt.Bond) (f : Factory) : List (Nat × Option Bool) :=
  let n := net b.uses.proceeds f
  [(28,some (Issue.percentAtLeast 95 (used n f) n)),(29,Tribal.resolved g),
   (30,some (Issue.percentAtLeast 95 (landed f) n)),(33,some (!Alt.isPrivate b.uses)),
   (34,some f.expectsAtIssueToMeetEmploymentTest),(35,some (!f.relatedGroups.any prohibited))]

def qualifiedManufacturing (g : Government) (b : Alt.Bond) (f : Factory) : Option Bool :=
  if proper b.uses.proceeds f then combine true ((parts g b f).map Prod.snd) else none

theorem six_requirements (g : Government) (b : Alt.Bond) (f : Factory) :
    qualifiedManufacturing g b f = some true ↔
      proper b.uses.proceeds f ∧
      Lists.read (.logic .allOf) [28,29,30,33,34,35] ⟨some true,.checks (parts g b f)⟩ =
        .resolved (.test (.condition true)) := by
  have a : (parts g b f).map Prod.fst = [28,29,30,33,34,35] := rfl
  simp [qualifiedManufacturing,Lists.read,select,Operator.arityOk,Values.positions,a,conclusion]
  cases combine true ((parts g b f).map Prod.snd) <;> simp [supports]

theorem all_checks (xs : Checks) : combine true xs = some true ↔ ∀ b ∈ xs, b = some true := by
  unfold combine
  simp only [Bool.not_true]
  constructor
  · intro z m mem; split at z <;> try contradiction
    split at z <;> try contradiction
    rcases m with _ | (_|_) <;> grind
  · intro ys; grind

theorem two_uses (g : Government) (b : Alt.Bond) (q : Factory) (p : proper b.uses.proceeds q) :
    let n := net b.uses.proceeds q
    qualifiedManufacturing g b q = some true ↔
      19*n ≤ 20*used n q ∧ Tribal.resolved g = some true ∧ 19*n ≤ 20*landed q ∧
      ¬ Alt.isPrivate b.uses ∧ q.expectsAtIssueToMeetEmploymentTest ∧
      ¬ q.relatedGroups.any prohibited := by
  have w := uses_bounded q _ p
  simp [qualifiedManufacturing,p,parts,all_checks,Issue.percentAtLeast,w.1,w.2.1,w.2.2]
  grind
end TaxLaw.Tribal
