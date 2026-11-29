import TaxLaw.LocalReading

/-! Bind a conditional interpretation to *all* ordered printed units.
    The second copy of the text and version comes from the frozen source
    via Incorporated. Equality is a kernel obligation, not a review. -/
namespace TaxLaw.SourceReading

structure Article (sectionNumber : String) where
  rule : LocalReading.Reading

structure Printed where
  ref : String
  version : Evidence.Anchor
  body : List (String × String)
  article : Article ref

structure Attached where
  source : Printed
  version : Evidence.Anchor
  body : List (String × String)
  versionMatches : version = source.version
  textMatches : body = source.body

def asDraft (p : Attached) : Whole.Draft :=
  let r := p.source.article.rule
  ⟨p.version,2025,r.spec,r.run,r.correct⟩

theorem exact_text (p : Attached) : (asDraft p).sectionVersion = p.source.version ∧
    p.body = p.source.body := ⟨p.versionMatches,p.textMatches⟩

/-- Most decisions require a separately established version and
    jurisdiction. Unknown is distinct from a negative finding. -/
inductive Decision (α : Type) where
  | review | outside | effect (result : α)
  deriving DecidableEq, Repr, Lean.ToJson

structure Subject (α : Type) where
  /-- Whether this version governs, including scope, other overrides
      and prerequisite facts. None when any is still open. -/
  governing : Option Bool
  facts : α

variable {α β : Type}

def unavailable (s : Subject α) : Decision β :=
  if s.governing.isNone then .review else .outside

def applyWhen (s : Subject α) (trigger : Bool) (effect : β) : Decision β :=
  if s.governing == some true && trigger then .effect effect else unavailable s

theorem requires_basis (s : Subject α) (a : Bool) (y : β) :
    (applyWhen s a y = .effect y ↔ s.governing = some true ∧ a = true) ∧
    (s.governing = none → applyWhen s a y = .review) := by
  cases s with
  | mk g x =>
    cases g with
    | none => simp [applyWhen,unavailable]
    | some w => cases w <;> cases a <;> simp [applyWhen,unavailable]

theorem apply_checked (s : Subject α) (a e : Bool) (ordinary special y : β)
    (h : a = true → y = if e then special else ordinary) :
    Rules.Clauses (s.governing = some true ∧ a = true) (e = true)
      (unavailable s) (.effect ordinary) (.effect special) (applyWhen s a y) := by
  simp only [Rules.Clauses,applyWhen,Bool.and_eq_true,beq_iff_eq]
  grind

def checked (a e : α → Bool) (ordinary special y : α → β)
    (h : ∀ x, a x = true → y x = if e x then special x else ordinary x) : LocalReading.Reading :=
  ⟨⟨Subject α,Decision β,(fun s => s.governing = some true ∧ a s.facts = true),
     (fun s => e s.facts = true),unavailable,(fun s => .effect (ordinary s.facts)),
     (fun s => .effect (special s.facts))⟩,
    (fun s => applyWhen s (a s.facts) (y s.facts)),
    fun s => apply_checked s _ _ _ _ _ (h s.facts)⟩

def direct (a : α → Bool) (y : α → β) : LocalReading.Reading :=
  checked a (fun _ => false) y y y (fun _ _ => rfl)

end TaxLaw.SourceReading
