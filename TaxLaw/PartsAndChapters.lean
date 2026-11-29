import TaxLaw.SharingAndExpiry
namespace TaxLaw.ConstructionLaw
open Lean
open Conform (TaxPart Numbered)
deriving instance Repr,ToJson,FromJson for TaxPart,Numbered
deriving instance DecidableEq for Numbered
def taxPart (company : Bool) := if company then 11 else 10
def partName (company : Bool) := if company then "Corporation Tax Law" else "Personal Income Tax Law"
def citation (company : Bool) (part : Nat) :=
 if part=taxPart company then some (partName company) else none
theorem cite_by_name (company : Bool) (p : Nat) (v : String) :
    citation company p=some v ↔
    ((company ∧ p=11 ∧ v="Corporation Tax Law") ∨
      (¬company ∧ p=10 ∧ v="Personal Income Tax Law")) := by
  cases company <;> simp [citation,taxPart,partName,eq_comm]
structure Context where
  inPart : Nat
  meaningInGeneralChapter : String
  requiredBySpecificContext : Option String
  deriving Repr,ToJson,FromJson
def construe (company : Bool) (z : Context) :=
 if z.inPart=taxPart company then
   some (z.requiredBySpecificContext.getD z.meaningInGeneralChapter)
 else none
theorem definition_overridden (company : Bool) (z : Context) (v : String) :
    construe company z=some v ↔ z.inPart=taxPart company ∧
    ((z.requiredBySpecificContext=none ∧ v=z.meaningInGeneralChapter) ∨
     z.requiredBySpecificContext=some v) := by
  cases k:z.requiredBySpecificContext <;> simp [construe,k,eq_comm]

def taxAndPredecessors (x : TaxPart × Bool) :=
 !x.2 && (Conform.companyChapters x.1 || x.1 == .franchisePredecessor || x.1 == .incomePredecessor)
theorem general_application (x : TaxPart × Bool) (v : Bool) :
  some (taxAndPredecessors x)=some v ↔
   (v=true ↔ ¬x.2 ∧ x.1∈[.ch2,.ch2_5,.ch3,.franchisePredecessor,.incomePredecessor]) := by
  cases v <;> simp [taxAndPredecessors,Conform.companyChapters,or_assoc,and_assoc]

def framed (x : Numbered × String × Bool) :=
 if x.2.2 then none else some (Conform.referenceContext x.1,x.2.1)
theorem bare_number (x : Numbered × String × Bool) (v : String × String) :
 framed x=some v ↔ ¬x.2.2 ∧ v.2=x.2.1 ∧
   ((x.1=.division ∧ v.1="this code") ∨ (x.1=.part ∧ v.1="this division") ∨
    (x.1=.chapter ∧ v.1="the chapter in which the reference is made") ∨
    (x.1=.article ∧ v.1="in the chapter in which the reference is made")) := by
   cases v; cases h:x.1 <;> simp [framed,Conform.referenceContext,h] <;> grind
def specificDefinition (inGeneralChapter : Bool) (applicableChapter : String) :=
 if inGeneralChapter then none else some applicableChapter
def specialChapter (p : Bool × String) := specificDefinition p.1 p.2
theorem chapter_specific (x : Bool × String) (v : String) :
 specialChapter x=some v ↔ ¬x.1 ∧ v=x.2 := by unfold specialChapter specificDefinition;grind

def referencedRegulation (x : Bool × String) :=
 if x.1 then some x.2 else none
theorem authorize_on_subject (x : Bool × String) (v : String) :
 referencedRegulation x=some v ↔ x.1 ∧ v=x.2 := by unfold referencedRegulation;grind
end TaxLaw.ConstructionLaw
