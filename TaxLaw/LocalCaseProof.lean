import TaxLaw.ReadingGroup
namespace TaxLaw.LocalCases
open Lean
open SourceReading (Decision)
open Evidence (Anchor)
open Whole (Specification Approval Draft Certificate)

variable {K Q R X Y : Type}

/-- A local reading names the enactment, specifies a fact domain
    and the three branches, and proves agreement with the ordinary
    query engine for every input. A missing answer means review. -/
structure Branches (X Y : Type) where
   subject : X → Bool
   overrideRule : X → Bool
   elsewhere : X → Option Y
   normal : X → Option Y
   exceptional : X → Option Y

def Branches.assigned (l : Branches X Y) (f : X) :=
   if l.subject f then if l.overrideRule f then l.exceptional f else l.normal f
   else l.elsewhere f

structure LocalRule (g : ByText.Group K Q R) where
   key : String
   article : K
   Facts : Type
   Value : Type
   ask : Facts → Q
   showAnswer : Value → R
   rule : Branches Facts Value
   agrees : ∀ f,(g.question article (ask f)).result=(rule.assigned f).map showAnswer

variable {g : ByText.Group K Q R}

def decideAnswer (w : Y → R) : Option Y → Decision R
   | none => .review
   | some n => .effect (w n)

def LocalRule.spec (p : LocalRule g) : Specification where
   Case := Option Bool × p.Facts
   Effect := Decision R
   applies := fun x => x.1=some true ∧ p.rule.subject x.2
   exception := fun x => p.rule.overrideRule x.2
   outside := fun x => match x.1 with
      | none => .review
      | some false => .outside
      | some true => decideAnswer p.showAnswer (p.rule.elsewhere x.2)
   ordinary := fun x => decideAnswer p.showAnswer (p.rule.normal x.2)
   special := fun x => decideAnswer p.showAnswer (p.rule.exceptional x.2)

def LocalRule.run (p : LocalRule g) (f : Option Bool × p.Facts) :=
   g.apply ⟨p.article,f.1,p.ask f.2⟩

theorem case_splits (p : LocalRule g) (x : Option Bool × p.Facts) :
    Rules.Clauses (p.spec.applies x) (p.spec.exception x) (p.spec.outside x)
       (p.spec.ordinary x) (p.spec.special x) (p.run x) := by
   rcases x with ⟨context,f⟩
   cases context with
   | none => simp [Rules.Clauses,LocalRule.spec];rfl
   | some a =>
     cases a
     · simp [Rules.Clauses,LocalRule.spec];rfl
     · have matchAnswer : p.run (some true,f)=decideAnswer p.showAnswer (p.rule.assigned f) := by
           simp only [LocalRule.run,ByText.Group.apply,LiteralLaw.attach,ByText.Group.program,p.agrees]
           cases p.rule.assigned f <;> rfl
       rw [matchAnswer]
       cases h : p.rule.subject f <;> cases j : p.rule.overrideRule f <;>
          simp [Rules.Clauses,LocalRule.spec,Branches.assigned,h,j]

def boundTo (p : LocalRule g) (page : Paragraphs.Page) :=
   page.model.sectionVersion.key=p.key ∧ page.model.year=2025 ∧ page.body.map Prod.snd=g.text p.article

def LocalRule.draft (p : LocalRule g) (page : Paragraphs.Page) : Draft :=
   ⟨page.model.sectionVersion,2025,p.spec,p.run,case_splits p⟩

theorem effect_iff (p : LocalRule g) (page : Paragraphs.Page) (t : boundTo p page)
    (x : Option Bool × p.Facts) (v : R) :
    p.run x=.effect v ↔ x.1=some true ∧ page.body.map Prod.snd=g.text p.article ∧
        ∃ n, p.rule.assigned x.2=some n ∧ p.showAnswer n=v := by
    simp only [LocalRule.run,ByText.Group.apply,LiteralLaw.complete_effect,ByText.Group.program,
       ←(g.question _ _).correct,p.agrees,t.2.2,true_and,Option.map_eq_some_iff]

variable {I : Type} (laws : I → LocalRule g) (page : I → Paragraphs.Page)

/-- Scope of the certificate is the stated local interpretation:
    every enabled question has these branches on this fact domain.
    Validity for a transaction, temporal scope and any incorporated
    or external standards must also be established. -/
def standard : Approval := fun k y s =>
   ∃ r, boundTo (laws r) (page r) ∧ (page r).model.sectionVersion=k ∧ y=2025 ∧ s=(laws r).spec

def allBound := ∀ r, boundTo (laws r) (page r)
def keys (items : List I) := items.map fun i => (page i).model.sectionVersion
def certify (ok : allBound laws page) (i : I) : Certificate (standard laws page) :=
   Whole.attest ((laws i).draft (page i)) ⟨i,ok i,rfl,rfl,rfl⟩

theorem verified_if_and_only_if_listed (items : List I) (ok : allBound laws page) (k : Anchor) (y : Nat) :
    Whole.approved (items.map (certify laws page ok)) k y ↔ y=2025 ∧ k∈keys page items := by
    simp [Whole.approved,keys,certify,Whole.attest,List.any_eq_true,LocalRule.draft];grind

theorem table_complete (items : List I) (ok : allBound laws page) (ne : items≠[]) :
    Whole.complete (keys page items) (items.map (certify laws page ok)) 2025 := by
    simp only [Whole.complete,Bool.and_eq_true,List.all_eq_true,verified_if_and_only_if_listed]
    refine ⟨?_,fun _ h=>⟨True.intro,h⟩⟩
    cases items <;> simp_all [keys]
end TaxLaw.LocalCases
