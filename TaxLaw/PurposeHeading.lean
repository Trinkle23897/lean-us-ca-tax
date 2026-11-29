import TaxLaw.UseWithin
namespace TaxLaw.Subclauses
open Lean
open Paragraphs
def Place.locator (x : Place) := "/".intercalate (x.key::x.path)
def Place.atPage (s : Place) (p : Page) :=
  s.anchor = p.model.sectionVersion ∧ (p.body[s.position]?).map Prod.fst = some s.locator

inductive LeadEnd where | prose | dash | colon
  deriving ToJson,FromJson,Repr,DecidableEq
def LeadEnd.text : LeadEnd → String | .prose => ", " | .dash => "—" | .colon => ":"
structure Heading where
  source : Place
  past : Nat
  labels : String
  purpose : Purpose
  delimiter : LeadEnd
  tail : String
  deriving ToJson,FromJson,Repr,DecidableEq
def Heading.line (m : Heading) :=
  (m.source.locator,m.labels ++ (m.purpose.caption ++ m.delimiter.text) ++ m.tail)
-- A scope-only heading can introduce multiple printed units.
-- A prose declaration must itself end in a list introducer
-- before any following unit can be carried under this heading.
def Heading.listed (h : Heading) := h.tail.endsWith "—" || h.tail.endsWith ":"
def Heading.bound (h : Heading) (p : Page) :=
  h.source.anchor = p.model.sectionVersion ∧
  p.body[h.source.position]? = some h.line ∧
  h.source.position < h.past ∧ h.past ≤ p.body.length ∧
  (h.past = h.source.position + 1 ∨ h.delimiter ≠ .prose ∨ h.listed)

-- Only whole-section CA headings are routed by flat positional
-- locators. A CA /5 is never treated as subdivision or paragraph (5).
def Heading.owns (h : Heading) (s : Place) :=
  same h.source s && h.source.position ≤ s.position && s.position < h.past &&
  (if s.key.startsWith "CA:" then h.purpose.level == .sectionLaw
   else (s.path.take h.source.path.length == h.source.path))

theorem placed (p : Page) (h : Heading) (s : Place)
    (head : h.bound p) (inside : h.owns s) :
    h.source.atPage p ∧ s.anchor = p.model.sectionVersion ∧ s.position < p.body.length ∧
    (h.delimiter = .prose → ¬h.listed → s.position = h.source.position) ∧
    (!s.key.startsWith "CA:" → h.source.path <+: s.path) := by
  obtain ⟨v,hdr,room,upper,inline⟩ := head
  have hp : h.source.atPage p := ⟨v,by simp [hdr,Heading.line]⟩
  simp only [Heading.owns,Bool.and_eq_true,decide_eq_true_eq,same_iff] at inside
  refine ⟨hp,by grind,by omega,by grind,?_⟩
  rw [List.prefix_iff_eq_take]
  grind

theorem stable_target (w : Heading) (p t : Page) (subject recipient : Place)
    (a : w.bound p) (s : w.owns subject) (used : recipient.atPage t)
    (samePurpose : reaches w.purpose w.source recipient = .inside) :
    p.model.sectionVersion = t.model.sectionVersion ∧
    subject.anchor = recipient.anchor ∧ recipient.position < t.body.length := by
  obtain ⟨eq,_⟩ := (within_purpose ..).mp samePurpose
  have correct := (placed _ _ _ a s).2.1
  obtain ⟨id,whereAt⟩ := used
  have inBounds : t.body[recipient.position]?.isSome := by
    cases k : t.body[recipient.position]? <;> simp_all
  simp at inBounds
  exact ⟨a.1.symm.trans (eq.trans id),correct.trans (a.1.symm.trans eq),inBounds⟩
end TaxLaw.Subclauses
