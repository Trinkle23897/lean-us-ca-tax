import TaxLaw.Incorporation

namespace TaxLaw.References
open Evidence Incorporation

/-- Multi-paragraph adoption and denial provisions. Every paragraph has
    its own operative-date and priority assumptions, even in one section. -/
structure Section where
  version : Anchor
  regime : Regime
  rules : List Directive
  operativeBody : List (String × String)
  multiple : 2 ≤ rules.length
  printed : operativeBody = rules.map (fun p => (p.source.key, p.words))
  positions : (rules.zipIdx.all fun (p,i) =>
    p.source.key == version.key ++ "/" ++ toString i && p.regime == regime) = true

/-- Normalize an address to the named ancestor only when the section and
    every component of the statutory path match. Never use a string prefix. -/
def query (n : Exclusion.Quoted) (x : Context) : Context :=
  let p := n.rule.destination
  let path := p.parts.map Exclusion.Part.label
  if x.address.number = p.sectionNo ∧ x.address.labels.take path.length = path
    then {x with address := {x.address with labels := path}} else x

theorem ancestor (n : Exclusion.Quoted) (x : Context) (rest : List String)
    (number : x.address.number = n.rule.destination.sectionNo)
    (path : x.address.labels = (n.rule.destination.parts.map Exclusion.Part.label) ++ rest) :
    (query n x).address.key = n.target.key := by
  rw [← n.sameTo]
  simp [query, path, number, Address.key, Exclusion.Place.key, List.map_map, Function.comp_def]

def matched (q : Section) (x : Context) (negative : Bool) : List Effect :=
  q.rules.filterMap fun t =>
    match t with
    | .deny _ n =>
      let z := query n x
      if negative && applies t z then some (evaluate t z) else none
    | .adopt _ =>
      if !negative && applies t x then some (evaluate t x) else none

/-- Multiple applicable directives of the same kind require review.
    The order of the list alone gives neither authority nor priority. -/
def unique : List Effect → Effect
  | [] => .outside
  | [e] => e
  | _ => .reviewPriority

def resolve (q : Section) (x : Context) : Effect :=
  let denials := matched q x true
  if denials.isEmpty then unique (matched q x false) else unique denials

def anyRule (q : Section) (x : Context) :=
  matched q x false ≠ [] ∨ matched q x true ≠ []

theorem branches (q : Section) (x : Context) :
    Rules.Clauses (anyRule q x) (matched q x true ≠ []) .outside
      (unique (matched q x false)) (unique (matched q x true)) (resolve q x) := by
  unfold Rules.Clauses anyRule resolve
  cases matched q x false <;> cases matched q x true <;> simp [unique]

theorem specific_exclusion (q : Section) (x : Context)
    (deny : matched q x true = [.excludedHere]) : resolve q x = .excludedHere := by
  simp [resolve,deny,unique]

private theorem cannot_refer (q : Section) (x : Context) (date : Nat) :
    Effect.refer date ∉ matched q x true := by
  unfold matched
  simp only [List.mem_filterMap]
  rintro ⟨d,_,h⟩
  cases d with
  | adopt => simp at h
  | deny r n =>
    simp only [Bool.true_and, evaluate, ordinary] at h
    grind

theorem needs_clearance (q : Section) (x : Context) (date : Nat)
    (refers : resolve q x = .refer date) :
    matched q x true = [] ∧ matched q x false = [.refer date] := by
  have no := cannot_refer q x date
  unfold resolve at refers
  cases h : matched q x true with
  | cons a rest =>
    cases rest <;> simp [h,unique] at refers no; grind
  | nil =>
    simp [h] at refers
    cases g : matched q x false with
    | nil => simp [g,unique] at refers
    | cons a rest => cases rest <;> simp [g,unique] at refers ⊢; grind

def draft (q : Section) : Whole.Draft :=
  ⟨q.version,2025, ⟨Context,Effect,anyRule q,(fun x => matched q x true ≠ []),
    (fun _ => .outside),(fun x => unique (matched q x false)),
    (fun x => unique (matched q x true))⟩,resolve q,branches q⟩

end TaxLaw.References
