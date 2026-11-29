import California.Links
import Lean.Data.Json

namespace California.Code
open Lean

structure Counts where
  headings : Nat
  versions : Nat
  numbers : Nat
  multiversion : Nat
  blocks : Nat := 0
  tables : Nat := 0
  noEffectiveField : Nat := 0
  directIRC : Nat := 0
  namedRTC : Nat := 0
  namedAbsent : Nat := 0
  formerRTC : Nat := 0
  formerBare : Nat := 0
  federal : Nat := 0
  external : Nat := 0
  bare : Nat := 0
  bareMissing : Nat := 0
  deriving ToJson

def inspect : Except String Counts := do
  let all := sections snapshot
  let trees := Std.HashSet.ofList (headings.map Heading.path)
  if trees.size != headings.length then throw "duplicate heading path"
  for h in headings do
    let parent := String.intercalate "." (h.path.splitOn ".").dropLast
    if parent != "" && !trees.contains parent then throw s!"orphan heading {h.path}"
  let mut ids : Std.HashSet String := {}
  let mut counts : Std.HashMap String Nat := {}
  for v in all do
    if !trees.contains v.heading || v.body.isEmpty then throw s!"orphan section {v.key.version}"
    if ids.contains v.key.version then throw s!"duplicate key {v.key.version}"
    ids := ids.insert v.key.version
    counts := counts.insert v.key.number (counts.getD v.key.number 0 + 1)
  let mut s : Counts := {
    headings := trees.size, versions := ids.size, numbers := counts.size,
    multiversion := (counts.toList.filter fun p => p.2 > 1).length }
  for v in all do
    s := {s with blocks := s.blocks + v.body.length}
    if v.effectiveField.isNone then s := {s with noEffectiveField := s.noEffectiveField + 1}
    if v.adoption.isSome then s := {s with directIRC := s.directIRC + 1}
    for b in v.body do
      if let .table _ := b then s := {s with tables := s.tables + 1}
    for r in v.references do
      let some b := v.body[r.block]? | throw s!"missing anchor {v.key.version}"
      if !b.text.contains r.number then throw s!"bad target {v.key.version}"
      match r.scope with
      | .thisCode =>
        s := {s with
          namedRTC := s.namedRTC + 1,
          namedAbsent := s.namedAbsent + if counts.contains r.number then 0 else 1}
      | .formerRTC => s := {s with formerRTC := s.formerRTC + 1}
      | .formerBare => s := {s with formerBare := s.formerBare + 1}
      | .federal => s := {s with federal := s.federal + 1}
      | .external => s := {s with external := s.external + 1}
      | .candidate | .unqualified =>
        if (r.scope == .candidate) != counts.contains r.number then throw "Bad candidate classification"
        s := {s with
          bare := s.bare + 1,
          bareMissing := s.bareMissing + if counts.contains r.number then 0 else 1}
  return s

/-- In the snapshot §18152 expressly rejects IRC §1202. The proviso is
    applicability of this version. This says nothing about share eligibility. -/
theorem small_business_stock :
    (locate snapshot (49, 12)).map (fun v => (v.key.number, v.adoption)) =
      some ("18152", some ⟨"1202", false⟩) := by rfl

end California.Code
