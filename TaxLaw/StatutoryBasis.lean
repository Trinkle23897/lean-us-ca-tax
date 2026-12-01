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

def Possible.fits (count : Nat) (sole : Bool) (p : Possible) : Bool :=
  !p.labels.isEmpty && (!sole || p.positions.length == 1) &&
    p.positions.all fun (i,j) => decide (i < j ∧ j ≤ count)

theorem bounded_label (p : Possible) (count : Nat) (sole : Bool)
    (fits : p.fits count sole) {i j : Nat} (mem : (i,j) ∈ p.positions) :
    i < j ∧ j ≤ count := by
  unfold Possible.fits at fits
  rw [Bool.and_eq_true] at fits
  exact of_decide_eq_true (List.all_eq_true.mp fits.2 (i,j) mem)

structure Identification where
  finding : String
  note : String
  sources : List String
  deriving FromJson

def Identification.documented (r : Identification) : Bool :=
  ["former","moved","located","otherLaw","notCitation","unresolved"].contains r.finding &&
    !r.note.trimAscii.isEmpty && !r.sources.isEmpty &&
    r.sources.all (fun u => u.startsWith "https://")

structure Target where
  item : String
  resolution : String
  identification : Option Identification := none
  otherCode : Option Json := none
  deriving FromJson

def Target.gap (t : Target) : Bool :=
  ["unassigned","noCurrentSection","noBody","missingSubdivision","checkSubdivision","checkUnitStatus"].contains t.resolution

def Target.traced (t : Target) : Bool :=
  match t.identification with
  | none => !t.gap
  | some r => r.documented

theorem lookup_gap_explained (ts : List Target) (ok : ts.all Target.traced)
    (t : Target) (mem : t ∈ ts) (h : t.gap) :
    ∃ r, t.identification = some r ∧ r.documented := by
  have a := List.all_eq_true.mp ok t mem
  cases e : t.identification with
  | none => simp [Target.traced, e, h] at a
  | some r => exact ⟨r, rfl, by simpa [Target.traced, e] using a⟩

structure Named where
  position : Nat
  offset : Nat
  basis : String
  targets : List Target
  rangeInterior : Option (List Target)
  deriving FromJson

structure Edition where
  version : String
  digest : String
  deriving FromJson, BEq

structure OutsideLabel where
  code : String
  number : String
  version : String
  digest : String
  count : Nat
  resolution : String
  labels : List Possible
  deriving FromJson

/-- An address in another California code must refer to a specific edition
    of the numbered citation. Dates of operation can differ by edition. -/
private def checkAntecedent (named : List Named) (ref : Json) (sole : Bool) : Except String Unit := do
  let .ok a := ref.getObjVal? "antecedent" | do
    unless sole || (ref.getObjVal? "otherText").isOk do
      throw "Unexplained relative reference"
    return
  let .ok external := a.getObjVal? "externalVersions" | do
    unless sole do
      let note ← a.getObjValAs? String "note"
      if note.trimAscii.isEmpty then throw "Missing context for relative label"
    return
  let position ← ref.getObjValAs? Nat "position"
  let offset ← ref.getObjValAs? Nat "sectionOffset"
  let some n := named.find? (fun c => c.position == position && c.offset == offset)
    | throw "Missing numbered citation for external label"
  let versions ← fromJson? (α := List OutsideLabel) external
  if versions.isEmpty then throw "No edition for external label"
  for v in versions do
    let some t := n.targets.find? (fun t => t.item == v.number) | throw "Wrong section"
    let some o := t.otherCode | throw "Missing external editions"
    let current ← o.getObjValAs? (List Edition) "records"
    let earlier ← o.getObjValAs? (Option (List Edition)) "prior"
    let editions := current ++ earlier.getD []
    unless n.basis == v.code && editions.contains ⟨v.version,v.digest⟩ &&
        !v.labels.isEmpty && v.labels.all (Possible.fits v.count (v.resolution == "candidate")) do
      throw ("Wrong version or label positions in " ++ v.version)

/-- An inferred local address must designate a nonempty interval inside
    a version in this edition. Preserve ambiguous and missing labels. -/
def checkTargets (roster : Std.HashMap String Entry) (info : Json)
    (explained : Array Bool) : Except String Unit := do
  let named ← info.getObjValAs? (List Named) "citations"
  for row in named do
    let targets := row.targets ++ row.rangeInterior.getD []
    unless targets.all Target.traced do throw "Undocumented statutory reference"
    let disputed := targets.any fun t => t.identification.any (·.finding == "unresolved")
    if disputed && explained[row.position]? != some true then
      throw s!"No interpretation of disputed reference at position {row.position}"
  for ref in (← info.getObjValAs? (List Json) "relativeCitations") do
    let sole := (← ref.getObjValAs? String "resolution") == "candidate"
    checkAntecedent named ref sole
    let .ok key := ref.getObjValAs? String "section" | do
      if sole then throw "Relative label without a target version" else continue
    let some target := roster[key]? | throw ("Unknown target version " ++ key)
    let possible ← ref.getObjValAs? (List Possible) "possible"
    unless !possible.isEmpty && possible.all (Possible.fits target.positionCount sole) do
      throw ("Invalid target labels in " ++ key)

def Entry.validate (e : Entry) (anchor : Anchor) (body : Array (String × String))
    (unconfirmed : Bool) (roster : Std.HashMap String Entry) (explained : Array Bool) : Except String Nat := do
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
  checkTargets roster info explained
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
