import TaxLaw.EnclosingPurposes
namespace TaxLaw.Subclauses
open Lean
open Paragraphs
structure Entry (p : Page) where
  value : Heading
  bound : value.bound p

def index {page : Page} (items : List (Entry page)) := items.map Entry.value
def UsePoints (q : Path) (p : Page) :=
  q.first.atPage p ∧ q.last.atPage p ∧ ∀ h ∈ q.applications, h.target.atPage p
theorem observed {p : Page} (items : List (Entry p)) (use : Path) (anchors : UsePoints use p)
    (proper : ordered (index items) use) : use.printed p := by
  refine ⟨anchors.1,anchors.2.1,?_⟩
  intro h mem
  obtain ⟨d,_,eq⟩ := List.mem_map.mp (every_step _ _ _ proper _ mem)
  exact ⟨eq ▸ d.bound,anchors.2.2 h mem⟩

def registered {p : Page} (items : List (Entry p)) (q : Invocation) := inspect ⟨index items,q⟩
theorem from_catalogue {p : Page} (items : List (Entry p)) (use : Path)
    (identified : UsePoints use p) (m : Quoted.Mark) (rule : p.body[use.first.position]? = some m.line)
    (facts : Quoted.Facts) (effect : Quoted.Outcome) :
    (registered items ⟨use,some (m.piece,facts)⟩).localInference = some (.resolved effect) ↔
      ordered (index items) use ∧ use.printed p ∧
      p.body[use.first.position]? = some (use.first.locator,m.before++m.piece.render++m.after) ∧
      use.applications ≠ [] ∧ Allowed use.last use.first use.applications ∧ Quoted.Supports m.piece facts effect := by
  unfold registered
  rw [controlled]
  constructor
  · rintro ⟨o,rest⟩
    have h := observed items use identified o
    exact ⟨o,h,(from_printed use p h m rule facts effect).1,rest⟩
  · rintro ⟨o,_,_,rest⟩; exact ⟨o,rest⟩

theorem confirmed {p : Page} (items : List (Entry p)) (q : Invocation) (u : UsePoints q.use p) :
    (registered items q).allStepsConfirmed ↔ ordered (index items) q.use ∧ q.use.printed p ∧
      q.use.applications ≠ [] ∧ Allowed q.use.last q.use.first q.use.applications := by
  cases h : ordered (index items) q.use <;> simp [registered,inspect,assess,h,accepted]
  exact fun _ _ => observed items _ u h
end TaxLaw.Subclauses
