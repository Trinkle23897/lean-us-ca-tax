import TaxLaw.TiesToEarlierLaw
namespace TaxLaw.ConstructionLaw
open Lean
deriving instance Repr,ToJson,FromJson for Conform.Invalidation
inductive Caption where
 | division | part | chapter | article | sectionHeading | subsection | other
 deriving DecidableEq,Repr,ToJson,FromJson
def replacementCaption (x : Caption × String × String) :=
 if x.1=.other then none else some (Conform.unchangedByHeading x.2.1 x.2.2)
theorem unaltered (x : Caption × String × String) (v : String) :
  replacementCaption x=some v ↔
  x.1≠.other ∧ ∀ title, Conform.unchangedByHeading x.2.1 title=v := by
  simp [replacementCaption,Conform.unchangedByHeading]
def remainingLaw (x : Conform.Invalidation) := provenIf (Conform.preservesRest x)
theorem applies_elsewhere (x : Conform.Invalidation) (v : Bool) :
 remainingLaw x=some v ↔ v=true ∧ x.reasonablySeparable ∧ x.adjudgedUnconstitutional ∧
   (¬x.thisPortion ∨ (x.applicationOnly ∧ ¬x.samePersonAndCircumstances)) := by
   simp [remainingLaw,positive_only,Conform.preservesRest];grind
def noticeByPost (p : Bool × Bool × Bool) := provenIf (Conform.anyMail p.1 p.2.1 p.2.2)
theorem permitted_notice (p : Bool × Bool × Bool) (v : Bool) :
 noticeByPost p=some v ↔ ¬p.1 ∧ p.2.1 ∧ p.2.2 ∧ v=true := by
 simp [noticeByPost,positive_only,Conform.anyMail,and_assoc]
def related (company : Bool) (s : String) := provenIf ((Conform.relatedLaws company).contains s)
theorem outside_list (c : Bool) (s : String) (v : Bool) :
   related c s=some v ↔ v=true ∧
   (s∈["BPC 9891 ff.","RTC Part 10.2","RTC Part 10.7","Gov. 15700-15702.1"] ∨
    (c ∧ s∈["Corp. 1502, 2204-2206, 6210, 6810, 8210, 8810","Corp. 2104, 191(d)",
            "RTC Part 10","RTC Part 18"]) ∨
    (¬c ∧ s∈["RTC Part 10.5","RTC Part 11","BPC 7464.5 ff."])) := by
   cases c <;> simp [positive_only,related,Conform.relatedLaws] <;>grind
end TaxLaw.ConstructionLaw
