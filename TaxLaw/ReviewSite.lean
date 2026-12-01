import TaxLaw.ReviewEvidence

namespace TaxLaw.ReviewEvidence
open Lean CodeConstructionLaw

/-- Position and claim use the same zero-based indices as claimAt. -/
structure Address where
  version : String
  position : Nat
  claim : Nat
  deriving DecidableEq, Repr, ToJson, FromJson

structure Site where
  address : Address
  digest : String
  locator : String
  words : String
  message : String
  sample : String
  replay : Nat
  basis : String
  sources : List String
  lemma : String
  rule : Rule

def Site.anchor (s : Site) : Evidence.Anchor := ⟨s.address.version, s.digest⟩

def Site.matches (s : Site) (p : Paragraphs.Page) : Prop :=
  p.model.sectionVersion = s.anchor ∧
  p.body[s.address.position]? = some (s.locator, s.words)

def Site.name (s : Site) : String :=
  s!"«{s.address.version}#{s.address.position}.{s.address.claim}»"

def Site.input (s : Site) (facts : s.rule.Facts) : Json :=
  Json.mkObj [("review", toJson s.address), ("facts", s.rule.encode facts)]

/-- A standalone proof about the entire typed result, including missing facts
    and conflicting readings. The site comes from the installed catalogue. -/
def Site.witness (s : Site) (facts : s.rule.Facts) (result : List (Judgment Effect)) : String :=
  "import TaxLaw.ReviewCatalogue\nset_option maxRecDepth 100000\n" ++
  "set_option maxHeartbeats 10000000\nnamespace FollowUp\n" ++
  "def site := TaxLaw.ReviewCatalogue." ++ s.name ++ "\n" ++
  "def input : site.rule.Facts := " ++ s.rule.literal facts ++ "\n" ++
  "def expected : List (TaxLaw.CodeConstructionLaw.Judgment TaxLaw.ReviewEvidence.Effect) := " ++
  (repr result).pretty 1000000 ++ "\n" ++
  "theorem checked : site.rule.answer input = expected := by decide +kernel\n" ++
  "end FollowUp\n"

def Site.calculate (s : Site) (facts : s.rule.Facts) (proof : Bool) : Json :=
  let values := s.rule.answer facts
  if proof then Json.mkObj [("result", toJson values), ("source", toJson (s.witness facts values))]
  else toJson values

def Site.describe (s : Site) : Json :=
  Json.mkObj [
    ("address", toJson s.address), ("digest", toJson s.digest), ("locator", toJson s.locator),
    ("words", toJson s.words), ("message", toJson s.message), ("sample", toJson s.sample),
    ("original", toJson s!"Rechecked.checked{s.replay}"), ("basis", toJson s.basis),
    ("sources", toJson s.sources), ("lemma", toJson s.lemma),
    ("checked", toJson ("ReviewChecks." ++ s.name)),
    ("template", s.input s.rule.sample), ("result", s.calculate s.rule.sample false)]

/-- Match against the installed catalogue before decoding the dependent fact
    type. Compare the entire request with a re-encoding to reject stray fields. -/
def evaluate (sites : List Site) (request : Json) (proof : Bool) : Except String Json := do
  let address ← request.getObjValAs? Address "review"
  let some site := sites.find? (·.address == address)
    | throw "Unknown review address. Use reviews KEY to list exact versions and indices."
  let facts ← site.rule.decode (← request.getObjVal? "facts")
  if site.input facts != request then
    throw "Unknown, invalid or omitted field. Compare to a full review template."
  return site.calculate facts proof

def named (sites : List Site) (action i : String) (j : Option String) : Except String Json := do
  let some position := i.toNat? | throw "Position must be a nonnegative integer."
  let claim := j.bind String.toNat?
  if j.isSome && claim.isNone then throw "Claim must be a nonnegative integer."
  match sites.filter (fun s => s.address.position == position &&
      (claim.isNone || claim == some s.address.claim)) with
  | [s] =>
    if action == "template" then return s.input s.rule.sample
    return s.calculate s.rule.sample (action == "witness")
  | [] => throw "No follow-up at this position and claim. Use reviews KEY."
  | _ => throw "Several follow-ups share this position. Specify a claim from reviews KEY."

end TaxLaw.ReviewEvidence
