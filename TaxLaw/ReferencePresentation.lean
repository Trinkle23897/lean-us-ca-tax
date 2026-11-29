import TaxLaw.LegalEffectOfReferences
namespace TaxLaw.ConstructionLaw
open Lean
/- These forms reconstruct only the enumerated sections. A citation can
   refer to several provisions. Return the phrase as printed, including
   its punctuation. No text search can mark an unlisted section inert. -/
inductive PointerPart where
 | see (subject citation : String)
 | both (subject citation secondSubject secondCitation : String)
 | shared (subject first second : String)
 | introduction (context : String)
 | repeal6040

abbrev Displayed := String × List String
def PointerPart.printed : PointerPart → List Displayed
 | .see x c => [(x ++ " see " ++ c,[c])]
 | .both x c y d => [(x ++ " see " ++ c ++ ", and " ++ y ++ " see " ++ d,[c,d])]
 | .shared x c d => [(x ++ " see—",[]),(c,[c]),(d,[d])]
 | .introduction x => [(x ++ "—",[])]
 | .repeal6040 => [("Repealed. Pub. L. 89–44, title III, § 305(b) , June 21, 1965 , 79 Stat. 148 ]",[])]
def render (ps : List PointerPart) := (ps.flatMap PointerPart.printed).map Prod.fst
def queryRows (xs : List Displayed) : Option Nat → Option (List String)
 | none => some (xs.flatMap Prod.snd)
 | some i => xs[i]?.map Prod.snd

structure Located where
  citations : List String
  independentEffect : Bool
  deriving Repr,DecidableEq,ToJson

def showWhat (ps : List PointerPart) (index : Option Nat) : Option Located :=
 (queryRows (ps.flatMap PointerPart.printed) index).map
    (fun refs => ⟨refs,Examination.interpretiveEffect .seeCrossReference⟩)
theorem every_location (ps : List PointerPart) (index : Option Nat) (v : Located) :
    showWhat ps index = some v ↔
       v.independentEffect = false ∧
       queryRows (ps.flatMap PointerPart.printed) index = some v.citations := by
  unfold showWhat
  cases queryRows (ps.flatMap PointerPart.printed) index <;> cases v <;>
    simp [Examination.interpretiveEffect,eq_comm,and_comm]
theorem valid_index (ps : List PointerPart) (i : Nat) :
    (showWhat ps i).isSome ↔ i < (render ps).length := by
  simp [showWhat,queryRows,render]

def seeRules {R : Type} (v : Located) : List (Enactment R) :=
  v.citations.map (fun _ => .pointer .seeCrossReference)
theorem at_any_point {R S : Type} (before after : List (Enactment R))
    (v : Located) (apply : S → R → S) (s : S) :
    (before ++ seeRules v ++ after).foldl (step apply) s =
    (before ++ after).foldl (step apply) s := by
  apply placement_immaterial
  simp [List.filterMap_append,seeRules,operative]
end TaxLaw.ConstructionLaw
