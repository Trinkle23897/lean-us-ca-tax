import TaxLaw.Evidence

namespace TaxLaw.StatutoryBasis
open Lean Evidence

structure Entry where
  anchor : Anchor
  positionCount : Nat
  data : String

structure Citation where
  position : Nat
  offset : Nat
  citation : String
  deriving FromJson

def Citation.slice (h : Citation) (line : String) : String :=
  ((line.drop h.offset).take h.citation.length).toString

def Citation.bound (body : Array (String × String)) (h : Citation) : Bool :=
  match body[h.position]? with
  | none => false
  | some (_,line) => !h.citation.isEmpty && h.slice line == h.citation

/-- Offsets count Unicode scalar values. The check ties an occurrence to
    one source position. It does not certify the legal force of its target. -/
theorem occurrence (body : Array (String × String)) (xs : List Citation)
    (ok : xs.all (Citation.bound body) = true) (c : Citation) (mem : c ∈ xs) :
    ∃ id line, body[c.position]? = some (id,line) ∧ c.citation ≠ "" ∧
      ((line.drop c.offset).take c.citation.length).toString = c.citation := by
  have h := List.all_eq_true.mp ok c mem
  cases e : body[c.position]? with
  | none => simp [Citation.bound, e] at h
  | some p =>
    rcases p with ⟨id,line⟩
    simp [Citation.bound, Citation.slice, e] at h
    exact ⟨id,line,rfl,h⟩

def Entry.review (e : Entry) : Except String Json := do
  let data ← Json.parse e.data
  let fields ← data.getObj?
  return .obj ((fields.insert "anchor" (toJson e.anchor)).insert "positionCount" (toJson e.positionCount))

def Entry.validate (e : Entry) (anchor : Anchor) (body : Array (String × String))
    (unconfirmed : Bool) : Except String Nat := do
  let info ← e.review
  let old ← info.getObjVal? "originalModel"
  if anchor != e.anchor || body.size != e.positionCount ||
      (← old.getObjValAs? Bool "scopeAssumed") != unconfirmed then
    throw ("Stale statutory evidence for " ++ anchor.key)
  let citations ← info.getObjValAs? (List Citation) "citations"
  unless citations.all (Citation.bound body) do
    throw ("Wrong source citation at " ++ anchor.key)
  for (_,ids) in (← (← info.getObjVal? "positionsToCheck").getObj?).toList do
    for id in (← fromJson? (α := List Nat) ids) do
      unless id < body.size do throw ("Invalid source position at " ++ anchor.key)
  return citations.length

abbrev Blocks := List (List Entry)
def anchors (blocks : Blocks) : List Anchor :=
  (blocks.map fun xs => xs.map Entry.anchor).flatten

theorem indexed (blocks : Blocks) (k : Anchor) :
    k ∈ anchors blocks ↔ ∃ row ∈ blocks.flatten, row.anchor = k := by
  simp [anchors, List.mem_flatten, List.mem_map]
  grind

end TaxLaw.StatutoryBasis
