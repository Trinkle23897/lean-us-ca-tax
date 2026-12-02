import TaxLaw.StatutoryCheck
import TaxLaw.Evidence

namespace TaxLaw.StatutoryCheck
open Lean Evidence

structure Paragraph where
  locator : String
  text : String
  interpretation : String
  deriving ToJson

/-- Additional comparisons between a statutory calculation and a
    particular year's filing instructions. -/
structure Worksheet where
  finding : String
  lemmas : List String
  deriving ToJson

/-- The same 2025 question, its authorities, and the limits of the reading
    accompany every use of the computational rule. -/
structure Site where
  anchor : Anchor
  yearBasis : String
  paragraphs : List Paragraph
  sources : List String
  assumptions : List String
  omissions : List String
  lemma : String
  rule : Rule
  worksheet : Option Worksheet := none
  sourceModule : Lean.Name := `TaxLaw.StatutoryCases

def Rule.equal (r : Rule) (x : r.Facts) (y : Outcome r.Effect) :=
  @decide _ (r.equalResults (r.run x) y)

theorem Rule.confirmed (r : Rule) (x : r.Facts) (y : Outcome r.Effect)
    (ok : r.equal x y = true) : r.run x = y ∧ r.law x y := by
  have h : r.run x = y := @of_decide_eq_true _ (r.equalResults _ _) ok
  exact ⟨h, (r.agrees x y).1 h⟩

def Site.name (s : Site) := "«" ++ s.anchor.key ++ "»"

def Site.input (s : Site) (x : s.rule.Facts) : Json :=
  Json.mkObj [("statute", toJson s.anchor), ("year", toJson 2025), ("facts", s.rule.encode x)]

/-- Keep the literal result and derive its specification from a kernel proof
    of the computation. The replay is valid for this digest and year. -/
def Site.witness (s : Site) (x : s.rule.Facts) (y : Outcome s.rule.Effect) : String :=
  "import " ++ s.sourceModule.toString ++ "\nset_option maxRecDepth 100000\n" ++
  "set_option maxHeartbeats 10000000\nnamespace Assessment\n" ++
  "def site := " ++ s.sourceModule.toString ++ "." ++ s.name ++ "\n" ++
  "theorem version : site.anchor = " ++ (repr s.anchor).pretty 100000 ++ " := rfl\n" ++
  "def input : site.rule.Facts := by\n  conv => whnf\n  exact " ++ s.rule.factLiteral x ++ "\n" ++
  "def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := by\n" ++
  "  conv => arg 1; whnf\n  exact " ++ s.rule.resultLiteral y ++ "\n" ++
  "theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=\n" ++
  "  site.rule.confirmed input expected (by decide +kernel)\nend Assessment\n"

def Site.calculate (s : Site) (x : s.rule.Facts) (proof : Bool) : Json :=
  let v := s.rule.run x
  let result := s.rule.encodeResult v
  if proof then Json.mkObj [("result", result), ("source", toJson (s.witness x v))] else result

def Site.describe (s : Site) : Json :=
  Json.mkObj [("anchor", toJson s.anchor), ("year", toJson 2025), ("yearBasis", toJson s.yearBasis),
    ("paragraphs", toJson s.paragraphs), ("sources", toJson s.sources),
    ("worksheet", toJson s.worksheet),
    ("assumptions", toJson s.assumptions), ("omissions", toJson s.omissions),
    ("lemma", toJson s.lemma), ("checked", toJson ("StatutoryChecks." ++ s.name)),
    ("template", s.input s.rule.sample), ("result", s.calculate s.rule.sample false)]

def evaluate (sites : List Site) (request : Json) (proof : Bool) : Except String Json := do
  let key ← (← request.getObjVal? "statute").getObjValAs? String "key"
  let some s := sites.find? (·.anchor.key == key)
    | throw "No such 2025 statutory reading. Use assess KEY to check the exact version."
  unless (← request.getObjVal? "statute") == toJson s.anchor &&
      (← request.getObjValAs? Nat "year") == 2025 do
    throw "This statutory reading requires the indicated source digest and year 2025."
  let x ← s.rule.decode (← request.getObjVal? "facts")
  if request != s.input x then
    throw "Unknown, invalid or missing field. Compare the complete assessment template."
  return s.calculate x proof

end TaxLaw.StatutoryCheck
