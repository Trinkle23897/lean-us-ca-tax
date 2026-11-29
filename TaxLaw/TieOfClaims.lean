import TaxLaw.RelativeFacts
namespace TaxLaw.ParentLaw
open Lean
open Kin
-- 'Against' means both parties claim. In the last path compare
-- against both the highest eligible parent's AGI and any claimant
-- other than a parent. Use only after the underlying child tests.
structure Priority where
  parent : Bool
  adjustedGross : Int
  competition : Competition
  otherNonparentWhenParentsDecline : Option Int
  deriving Repr,ToJson,FromJson
def validPriorityFacts (x : Priority) := match x.competition with
  | .eligibleParentsDecline _ => !x.parent
  | .nonparents _ => !x.parent && x.otherNonparentWhenParentsDecline.isNone
  | .parentAgainstParent m n _ =>
      x.parent && m ≤ 365 && n ≤ 365 && x.otherNonparentWhenParentsDecline.isNone
  | _ => x.otherNonparentWhenParentsDecline.isNone
def tiebreak (x : Priority) : Option Bool :=
  if !validPriorityFacts x then none
  else let won := Kin.priority x.parent x.adjustedGross x.competition
       match x.otherNonparentWhenParentsDecline with
       | none => won
       | some rival => if won == some true then Kin.prefer x.adjustedGross rival else won

def higher (a b : Int) (v : Bool) := if v then a > b else a < b
def Winning (x : Priority) (v : Bool) : Prop :=
  let y := x.adjustedGross
  match x.competition with
  | .uncontested => v = true
  | .parentAgainstNonparent => v = x.parent
  | .nonparents r => higher y r v
  | .parentAgainstParent m n r => if m = n then higher y r v else higher m n v
  | .eligibleParentsDecline r =>
     (y ≤ r ∧ v = false) ∨ (y > r ∧
      match x.otherNonparentWhenParentsDecline with | none => v = true | some a => higher y a v)
theorem claimant_order (x : Priority) (v : Bool) :
   tiebreak x = some v ↔ validPriorityFacts x ∧ Winning x v := by
  cases k : x.competition <;> cases s : x.otherNonparentWhenParentsDecline <;>
    simp [validPriorityFacts,Winning,tiebreak,k,s,Kin.priority,Kin.prefer,higher] <;> grind

open OrdinaryBase (Purpose152 protection coveredAbode)
open PersonalCredit
deriving instance Repr,ToJson,FromJson for MissingChild
structure Missing where
  link : OrdinaryBase.Link
  facts : MissingChild
  use : Purpose152
  deriving Repr,ToJson,FromJson
def protectedYears (x : Missing) :=
  OrdinaryBase.directChild x.link ∧ x.facts.nonFamilyKidnappingPresumedByAuthorities ∧
  x.facts.yearEndsWhileMissing ∧ x.facts.yearBegin ≤ x.facts.yearTurns18 ∧
   (∀ y ∈ x.facts.deathDeterminationYear, x.facts.yearBegin ≤ y)
def reliefWhileMissing (x : Missing) : Option (Bool × Bool) :=
  if x.facts.togetherBefore > x.facts.priorDays then none
  else some (protection x.facts x.link x.use)
theorem missing_years (x : Missing) (v : Bool × Bool) :
   reliefWhileMissing x = some v ↔ x.facts.togetherBefore ≤ x.facts.priorDays ∧
     (v.1 = true ↔ protectedYears x ∧ 2*x.facts.togetherBefore > x.facts.priorDays ∧
       x.use ∈ [Purpose152.dependency,.childCredit,.filingStatus,.earnedCredit]) ∧
     (v.2 = true ↔ protectedYears x ∧ x.facts.wasRelativeBefore) := by

  have y : (OrdinaryBase.directChild x.link && protectedChild x.facts) ↔ protectedYears x := by
     cases m : x.facts.deathDeterminationYear <;> simp [protectedYears,protectedChild,m,and_assoc]
  obtain ⟨a,b⟩ := v
  simp [reliefWhileMissing,protection,coveredAbode]
  grind
def yearMissing (y : Nat) (k : Purpose152) : Missing :=
  ⟨.childLine .byBirth 0,⟨true,true,2025,y,none,100,51,false⟩,k⟩
end TaxLaw.ParentLaw
