import TaxLaw.Incorporation
import TaxLaw.ListedRule

/-! Some USLM paths have both introductory and concluding language.
    Index the ordered text, without collapsing them into one clause.
    An index entry asserts a checked proposition, never its adequacy
    as a complete or legally authoritative translation. -/
namespace TaxLaw.Paragraphs
open Evidence
abbrev Body := List (String × String)

inductive Link (words : Body) where
  | assigned (first past : Nat) (fact : Witness) (rangeOk : first < past ∧ past ≤ words.length)
  | deny (i : Nat) (law : Exclusion.Quoted) (matching : words[i]? = some (law.source.key, law.words))
  | adopt (i : Nat) (law : Incorporation.Adoption) (matching : words[i]? = some (law.source.key, law.words))
  | phrase (i : Nat) (law : Quoted.Mark) (matching : words[i]? = some law.line)
  | enumeration (i j : Nat) (law : Lists.Mark) (matchAt : Lists.Bound law words i)
      (sizeOk : j = i + law.block.length)

variable {words : Body}

def Link.start : Link words → Nat
  | .assigned i .. | .deny i .. | .adopt i .. | .phrase i .. | .enumeration i .. => i

def Link.stop : Link words → Nat
  | .assigned _ j .. | .enumeration _ j .. => j
  | .deny i .. | .adopt i .. | .phrase i .. => i+1

def Link.kind : Link words → String
  | .assigned .. => "assigned"
  | .deny .. => "deny"
  | .adopt .. => "adopt"
  | .phrase .. => "phrase"
  | .enumeration .. => "enumeration"

-- The automatic cases specialize the proof term to that very
-- directive. A similar sentence elsewhere cannot supply its proof.
def Link.evidence : Link words → Witness
  | .assigned _ _ w _ => w
  | .deny _ law _ => witness "TaxLaw.Exclusion.sound" (Exclusion.sound law)
  | .adopt _ law _ => witness "TaxLaw.Incorporation.branches" (Incorporation.branches (.adopt law))
  | .phrase i law checked =>
    witness "TaxLaw.Quoted.bound_effect" (Quoted.bound_effect law words i checked)
  | .enumeration i _ law matched _ =>
    witness "TaxLaw.Lists.bound_effect" (Lists.bound_effect law words i matched)

def Link.enumerated : Link words → Option Lists.Mark
  | .enumeration _ _ law .. => some law
  | _ => none

def Link.fragment : Link words → Option Quoted.Mark
  | .phrase _ law _ => some law
  | _ => none

theorem in_range (a : Link words) : a.start < a.stop ∧ a.stop ≤ words.length := by
  cases a <;> simp only [Link.start,Link.stop]
  case assigned => assumption
  case enumeration i j m h n => rw [n]; exact Lists.fits m h
  all_goals
    rename_i i law verified
    have hit : words[i]?.isSome := by rw [verified]; rfl
    simp at hit
    omega

structure Page where
  model : Whole.Draft
  body : Body
  links : List (Link body)

def linked (p : Page) (i : Nat) : Bool :=
  p.links.any fun a => decide (a.start ≤ i ∧ i < a.stop)

def allLinked (p : Page) : Bool :=
  !p.body.isEmpty && (List.range p.body.length).all (linked p)

theorem resolution (p : Page) (i : Nat) :
    linked p i = true ↔ i < p.body.length ∧ ∃ a ∈ p.links,
      a.start ≤ i ∧ i < a.stop ∧ a.evidence.statement := by
  simp only [linked,List.any_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨a,h,x,y⟩
    have := in_range a
    exact ⟨by omega,a,h,x,y,a.evidence.proof⟩
  · rintro ⟨_,a,h,x,y,_⟩
    exact ⟨a,h,x,y⟩

theorem every_position (p : Page) (verified : allLinked p) (i : Nat) (h : i < p.body.length) :
    ∃ a ∈ p.links, a.start ≤ i ∧ i < a.stop ∧ a.evidence.statement := by
  simp only [allLinked,Bool.and_eq_true,List.all_eq_true,List.mem_range] at verified
  exact ((resolution p i).mp (verified.2 i h)).2

theorem neighboring_position_insufficient (p : Page) (i : Nat) (valid : i < p.body.length)
    (miss : ∀ a ∈ p.links, i < a.start ∨ a.stop ≤ i) : allLinked p = false := by
  cases h : allLinked p with
  | false => rfl
  | true =>
    obtain ⟨a,member,x,y,_⟩ := every_position p h i valid
    rcases miss a member with before | after <;> omega

/-- The extent of the book-wide theorem is the conditional model.
    It says nothing about whether the chosen predicates capture every
    real legal condition. A party need not accept those predicates. -/
def resolves (d : Whole.Draft) :=
  ∀ (x : d.spec.Case) (y : d.spec.Effect), y = d.evaluate x ↔
    Rules.Clauses (d.spec.applies x) (d.spec.exception x)
      (d.spec.outside x) (d.spec.ordinary x) (d.spec.special x) y

theorem section_outcomes (ks : List Anchor) (ds : List Whole.Draft) (y : Nat)
    (all : Whole.allModelled ks ds y = true) (k : Anchor) (required : k ∈ ks) :
    ∃ d ∈ ds, d.sectionVersion = k ∧ d.year = y ∧ resolves d := by
  simp only [Whole.allModelled,Bool.and_eq_true,List.all_eq_true,Whole.hasModel,
    List.any_eq_true,decide_eq_true_eq] at all
  obtain ⟨d,h,v,t⟩ := all.2 k required
  refine ⟨d,h,v,t,?_⟩
  intro x outcome
  constructor
  · rintro rfl; exact d.correct x
  · intro assigned
    exact Rules.determinate _ _ _ _ _ _ _ assigned (d.correct x)
end TaxLaw.Paragraphs
