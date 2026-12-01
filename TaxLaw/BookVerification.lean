import TaxLaw.ReadingEveryParagraph

namespace TaxLaw.BookVerification
open CodeConstructionLaw Evidence

/-- A page and the concrete question used to read its ordered paragraphs. -/
structure Program where
  page : Paragraphs.Page
  Key : Type
  Question : Type
  Reply : Type
  group : ByText.Group Key Question Reply
  key : Key
  reading : Interpretation group key
  source : CoversSource group page key reading
  year : page.model.year = 2025
  body : page.body.isEmpty = false

def install {K Q R : Type} {g : ByText.Group K Q R} {k} {p} {c : Interpretation g k}
    (h : CoversSource g p k c) (year : p.model.year = 2025) (body : p.body.isEmpty = false) :
    Program :=
  ⟨p, K, Q, R, g, k, c, h, year, body⟩

def Program.anchor (p : Program) : Anchor := p.page.model.sectionVersion

/-- The same section and paragraph reading for all facts in its declared
    domain. The governing context also has explicit unknown and outside cases. -/
def Guarantees (p : Program) : Prop :=
  p.page.model.year = 2025 ∧ p.page.body.isEmpty = false ∧ Paragraphs.resolves p.page.model ∧
  p.page.body.map Prod.snd = p.group.text p.key ∧ Nonempty p.reading.Facts ∧
  ∀ x : p.reading.Facts,
    let q := p.reading.ask x
    let plan := p.reading.terms x
    let rows := decidePlan plan
    p.group.apply ⟨p.key, none, q⟩ = .review ∧
    p.group.apply ⟨p.key, some false, q⟩ = .outside ∧
    p.group.apply ⟨p.key, some true, q⟩ = .effect (p.reading.reply rows) ∧
    (∀ i, (∃ v, claimAt rows i 0 = some v) ↔ i < p.page.body.length) ∧
    ∀ i j,
      (claimAt rows i j = some .unmet ↔
        ∃ n, claimAt plan.rows i j = some n ∧ ¬ n.condition) ∧
      (claimAt rows i j = some .excepted ↔
        ∃ n, claimAt plan.rows i j = some n ∧ n.condition ∧ n.exception) ∧
      (∀ e, claimAt rows i j = some (.enacted e) ↔
        ∃ n, claimAt plan.rows i j = some n ∧ n.condition ∧ ¬ n.exception ∧ n.effect = e)

theorem program_correct (p : Program) : Guarantees p := by
  refine ⟨p.year, p.body, ?_, p.source.1, p.reading.inhabited, ?_⟩
  · intro x y
    exact ⟨fun h => h.symm ▸ p.page.model.correct x,
      fun h => Rules.determinate _ _ _ _ _ _ _ h (p.page.model.correct x)⟩
  · intro x
    refine ⟨rfl, rfl, p.reading.runs x, ?_, ?_⟩
    · intro i
      have h := every_paragraph_answered _ _ (p.reading.covered x) i
      simpa only [← p.source.1, List.length_map] using h
    · intro i j
      have missed (n : Norm p.reading.Effect) := (three_judgments n n.effect).2.2
      have excepted (n : Norm p.reading.Effect) := (three_judgments n n.effect).2.1
      refine ⟨?_, ?_, every_effect_iff _ i j⟩
      · simp only [decision_at, Option.map_eq_some_iff, missed]
      · simp only [decision_at, Option.map_eq_some_iff, excepted]

structure Chapter where
  required : List Anchor
  programs : List Program
  aligned : programs.map Program.anchor = required

def roster (chapters : List Chapter) := (chapters.map Chapter.required).flatten
def programs (chapters : List Chapter) := (chapters.map Chapter.programs).flatten

theorem same_order (chapters : List Chapter) :
    (programs chapters).map Program.anchor = roster chapters := by
  induction chapters with
  | nil => rfl
  | cons c cs ih =>
    simp only [programs, roster, List.map_cons, List.flatten_cons, List.map_append,
      c.aligned] at *
    rw [ih]

theorem present (chapters : List Chapter) (a : Anchor) (h : a ∈ roster chapters) :
    ∃ p ∈ programs chapters, p.anchor = a ∧ Guarantees p := by
  rw [← same_order chapters, List.mem_map] at h
  obtain ⟨p, used, version⟩ := h
  exact ⟨p, used, version, program_correct p⟩

theorem at_index (chapters : List Chapter) (i : Nat) (a : Anchor) :
    (roster chapters)[i]? = some a ↔
    ∃ p, (programs chapters)[i]? = some p ∧ p.anchor = a ∧ Guarantees p := by
  rw [← same_order chapters, List.getElem?_map, Option.map_eq_some_iff]
  constructor
  · rintro ⟨p, used, version⟩
    exact ⟨p, used, version, program_correct p⟩
  · rintro ⟨p, used, version, _⟩
    exact ⟨p, used, version⟩

end TaxLaw.BookVerification
