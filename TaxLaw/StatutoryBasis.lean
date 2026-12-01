import TaxLaw.StatutoryQuestion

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

structure Possible where
  labels : List String
  positions : List (Nat × Nat)
  deriving FromJson

/-- An inferred local address must designate a nonempty interval inside
    a version in this edition. Preserve ambiguous and missing labels. -/
def checkTargets (roster : Std.HashMap String Entry) (info : Json) : Except String Unit := do
  for ref in (← info.getObjValAs? (List Json) "relativeCitations") do
    let sole := (← ref.getObjValAs? String "resolution") == "candidate"
    let .ok key := ref.getObjValAs? String "section" | do
      if sole then throw "Relative label without a target version" else continue
    let some target := roster[key]? | throw ("Unknown target version " ++ key)
    let possible ← ref.getObjValAs? (List Possible) "possible"
    if possible.isEmpty then throw ("Missing relative label at " ++ key)
    for label in possible do
      if label.labels.isEmpty || (sole && label.positions.length != 1) then
        throw ("Ambiguous reference at " ++ key)
      for (i,j) in label.positions do
        unless i < j && j ≤ target.positionCount do
          throw ("Invalid target interval in " ++ key)

def Entry.validate (e : Entry) (anchor : Anchor) (body : Array (String × String))
    (unconfirmed : Bool) (roster : Std.HashMap String Entry) : Except String Nat := do
  let info ← e.review
  let old ← info.getObjVal? "originalModel"
  if anchor != e.anchor || body.size != e.positionCount ||
      (← old.getObjValAs? Bool "scopeAssumed") != unconfirmed then
    throw ("Stale statutory evidence for " ++ anchor.key)
  if anchor.key.startsWith "CA:" then
    let comparison ← info.getObjVal? "comparison"
    let start ← comparison.getObjValAs? (Option String) "effectiveField"
    if start.getD "" > "2025-12-31" then
      let dates ← comparison.getObjVal? "dateReading"
      let bill ← comparison.getObjValAs? String "billDigest"
      let note ← dates.getObjValAs? String "note"
      if (← dates.getObjValAs? String "digest") != anchor.digest ||
          (← dates.getObjValAs? String "billDigest") != bill || note.trimAscii.isEmpty then
        throw ("Stale application date at " ++ anchor.key)
  let citations ← info.getObjValAs? (List Citation) "citations"
  let relatives ← info.getObjValAs? (List Citation) "relativeCitations"
  unless citations.all (Citation.bound body) && relatives.all (Citation.bound body) do
    throw ("Wrong source citation at " ++ anchor.key)
  checkTargets roster info
  let questions ← info.getObjValAs? (List StatutoryQuestion.Issue) "questions"
  unless StatutoryQuestion.partition 0 body.size questions &&
      questions.all (StatutoryQuestion.Issue.bound body) do
    throw ("Wrong assessment passage at " ++ anchor.key)
  for (_,ids) in (← (← info.getObjVal? "positionsToCheck").getObj?).toList do
    for id in (← fromJson? (α := List Nat) ids) do
      unless id < body.size do throw ("Invalid source position at " ++ anchor.key)
  return citations.length + relatives.length

abbrev Blocks := List (List Entry)
def anchors (blocks : Blocks) : List Anchor :=
  (blocks.map fun xs => xs.map Entry.anchor).flatten

theorem indexed (blocks : Blocks) (k : Anchor) :
    k ∈ anchors blocks ↔ ∃ row ∈ blocks.flatten, row.anchor = k := by
  simp [anchors, List.mem_flatten, List.mem_map]
  grind

end TaxLaw.StatutoryBasis
