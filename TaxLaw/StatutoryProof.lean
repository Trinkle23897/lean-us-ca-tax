import TaxLaw.StatutorySite
import TaxLaw.Paragraphs

namespace TaxLaw.StatutoryCheck
open Evidence

def Rule.applies (r : Rule) (x : r.Facts) : Prop :=
  ∃ v, r.law x (.ordinary v) ∨ r.law x (.special v)

def Rule.exception (r : Rule) (x : r.Facts) : Prop :=
  ∃ v, r.law x (.special v)

/-- Branches of the independently specified relation, including the
    difference between a negative determination and insufficient facts. -/
theorem Rule.branches (r : Rule) (x : r.Facts) :
    (r.applies x ∧ ¬r.exception x ↔ ∃ v, r.run x = .ordinary v) ∧
    (r.applies x ∧ r.exception x ↔ ∃ v, r.run x = .special v) ∧
    (¬r.applies x ↔ r.run x = .outside ∨ ∃ why, r.run x = .needs why) := by
  simp only [Rule.applies, Rule.exception, ← r.agrees]
  cases r.run x <;> simp

theorem Rule.unique (r : Rule) (x : r.Facts) :
    ∃ y, r.law x y ∧ ∀ z, r.law x z → z = y := by
  refine ⟨r.run x, (r.agrees x _).1 rfl, ?_⟩
  intro z h
  exact ((r.agrees x _).2 h).symm

def Rule.spec (r : Rule) : Whole.Specification where
  Case := r.Facts
  Effect := Outcome r.Effect
  applies := r.applies
  exception := r.exception
  outside x := match r.run x with
    | .needs why => .needs why
    | _ => .outside
  ordinary x := match r.run x with
    | .ordinary v => .ordinary v
    | _ => .outside
  special x := match r.run x with
    | .special v => .special v
    | _ => .outside

def Site.draft (s : Site) : Whole.Draft where
  sectionVersion := s.anchor
  year := 2025
  spec := s.rule.spec
  evaluate := s.rule.run
  correct := by
    intro x
    obtain ⟨usual, special, pending⟩ := s.rule.branches x
    constructor
    · intro h
      rcases pending.1 h with e | ⟨_, e⟩ <;> simp [Rule.spec, e]
    constructor
    · intro h k
      obtain ⟨_, e⟩ := usual.1 ⟨h,k⟩
      simp [Rule.spec, e]
    · intro h k
      obtain ⟨_, e⟩ := special.1 ⟨h,k⟩
      simp [Rule.spec, e]

def Site.body (s : Site) : Paragraphs.Body :=
  s.paragraphs.map fun line => (line.locator, line.text)

def Site.documented (s : Site) : Bool :=
  !s.yearBasis.isEmpty && !s.sources.isEmpty && !s.lemma.isEmpty &&
    s.paragraphs.any (fun line => !line.interpretation.isEmpty) &&
    (!s.omissions.isEmpty || s.paragraphs.all (fun line => !line.interpretation.isEmpty))

def Checked (s : Site) (p : Paragraphs.Page) : Prop :=
  p.model.sectionVersion = s.anchor ∧ p.model.year = 2025 ∧ p.body = s.body ∧
  s.documented = true ∧ ∀ x y, s.rule.run x = y ↔ s.rule.law x y

structure Assessment where
  site : Site
  page : Paragraphs.Page
  checked : Checked site page

/-- Explicitly limited to the stated inputs, interpretation and authority
    for this year. A reading with outstanding parts cannot be registered
    under this criterion. External legal approvals have their own type. -/
def WithinScope (a : Assessment) : Whole.Approval :=
  fun k yr spec => k = a.site.anchor ∧ yr = 2025 ∧
    spec = a.site.rule.spec ∧ a.site.omissions = [] ∧ Checked a.site a.page

def Assessment.certificate (a : Assessment) (full : a.site.omissions = []) :
    Whole.Certificate (WithinScope a) :=
  Whole.attest a.site.draft ⟨rfl, rfl, rfl, full, a.checked⟩

theorem every_position_explained (a : Assessment) (full : a.site.omissions = [])
    (line : Paragraph) (member : line ∈ a.site.paragraphs) :
    line.interpretation.isEmpty = false := by
  have h := a.checked.2.2.2.1
  simp [Site.documented, full] at h
  simpa using h.2 line member

theorem valid_only_here (a : Assessment) (k : Anchor) (yr : Nat) :
    (∃ c : Whole.Certificate (WithinScope a), c.sectionVersion = k ∧ c.year = yr) ↔
      k = a.site.anchor ∧ yr = 2025 ∧ a.site.omissions = [] := by
  constructor
  · rintro ⟨c, rfl, rfl⟩
    exact ⟨c.basis.1, c.basis.2.1, c.basis.2.2.2.1⟩
  · rintro ⟨rfl, rfl, h⟩
    exact ⟨a.certificate h, rfl, rfl⟩

/-- This register tracks the assessed provisions under their documented premises.
    It derives eligibility from the checked records, including exclusions. -/
def register (xs : List Assessment) (year : Nat) : List Anchor :=
  (xs.filter (fun a => decide (year = 2025 ∧ a.site.omissions = []))).map (·.site.anchor)

theorem registered_iff (xs : List Assessment) (yr : Nat) (k : Anchor) :
    k ∈ register xs yr ↔ ∃ a ∈ xs, ∃ c : Whole.Certificate (WithinScope a),
      c.sectionVersion = k ∧ c.year = yr := by
  simp only [register, List.mem_map, List.mem_filter, decide_eq_true_eq, valid_only_here]
  constructor
  · rintro ⟨a, ⟨member, y, clear⟩, key⟩
    exact ⟨a, member, key.symm, y, clear⟩
  · rintro ⟨a, member, key, y, clear⟩
    exact ⟨a, ⟨member, y, clear⟩, key.symm⟩

end TaxLaw.StatutoryCheck
