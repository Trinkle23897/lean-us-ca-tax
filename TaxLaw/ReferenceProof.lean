import TaxLaw.PrintedEffect
import TaxLaw.Paragraphs
namespace TaxLaw.Priority
open Lean
open Quoted
open Paragraphs
def destination : Piece → Option Address
  | .reference r => r.expected
  | _ => none

-- This theorem checks actual editions and address ranges. It does
-- not establish that the proposed interpretation of the citation,
-- the selected destination, or either edition legally governs.
def Routed (origin : Page) (i : Nat) (m : Mark) (target : Page) (a : Address) :=
  origin.body[i]? = some m.line ∧ origin.model.year = target.model.year ∧
  destination m.piece = some a ∧ a.within target.model.sectionVersion target.body

def slice (page : Page) (a : Address) := (page.body.drop a.first).take (a.past-a.first)

theorem two_sources (h : Routed source i m target a)
    (ok : interpret m.piece g (.reference f) = .resolved (.priority out)) :
    source.body[i]? = some (m.locator,m.before ++ m.piece.render ++ m.after) ∧
    target.model.year = source.model.year ∧ a.anchor = target.model.sectionVersion ∧
    (slice target a).length = a.past - a.first ∧ (slice target a).length > 0 ∧
    f.examined = some a ∧ f.operativeTextAndScopeConfirmed ∧
    ∃ code b, m.piece = .reference code ∧ code.op.issue = f.question ∧
      f.established = some b ∧ out = apply f.question b := by
  obtain ⟨matched,years,ptr,id,lo,hi⟩ := h
  have span : (slice target a).length = a.past-a.first := by
    simp only [slice,List.length_take,List.length_drop]; omega
  refine ⟨(bound_effect _ _ _ matched).1,years.symm,id,span,by omega,?_⟩
  obtain ⟨_,localH⟩ := ((marked m _ _ _).1).mp ok
  cases tag : m.piece <;> simp [tag,destination] at ptr
  rename_i s
  rw [tag] at localH
  cases localH with
  | priority supports =>
    obtain ⟨p,b,e,examined,scope,role,observed,result⟩ := supports
    have : p = a := Option.some.inj (e.symm.trans ptr)
    subst p
    exact ⟨examined,scope,s,b,rfl,role.symm,observed,role ▸ result⟩

def given (d : Address) (i : Issue) (b : Bool) := Facts.reference (answer d i b)
def found (r : RuleEffect) := Result.resolved (.priority r)
def point (op : Relation) (upper : Bool) (name : String) (a : Address) :=
  Piece.reference ⟨op,upper,name,some a⟩

theorem choose (a : Address) (r : Relation) (upper : Bool) (name : String) (b : Bool)
    (valid : !name.isEmpty) :
    interpret (point r upper name a) (some true) (given a r.issue b) = found (apply r.issue b) := by
  simp [interpret,point,Piece.valid,Sentence.valid,decideLocal,given,answer,decideReference,found,valid]

theorem missing_target (q : Sentence) (f : Finding) (g : Option Bool) (missing :
    q.expected = none ∨ f.examined ≠ q.expected ∨
    f.operativeTextAndScopeConfirmed = false ∨ f.question ≠ q.op.issue ∨ f.established = none) :
    interpret (.reference q) g (.reference f) ≠ .resolved y := by
  simp only [interpret,decideLocal,insufficient _ _ missing]
  cases g with
  | none => simp
  | some b => cases b <;> simp; grind
end TaxLaw.Priority
