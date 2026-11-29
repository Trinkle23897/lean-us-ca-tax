import TaxLaw.ReadingGroup
import TaxLaw.RetailAccounts
import TaxLaw.RetailWorksheet
namespace TaxLaw.GoodsLaw
open Lean
-- A provision defining or naming a term confers no tax by itself.
def Identifies (q : Prop) (v : Bool) := v = true ↔ q
theorem answers (s v : Bool) (p : Prop) (h : s ↔ p) :
   some s = some v ↔ Identifies p v := by unfold Identifies;rw [←h];grind
inductive Construction where
  | caption | definitions | sales | use
structure Part where
  construingThisPart : Bool
  contextRequiresOtherwise : Bool
  taxImposedByChapter : Nat
  deriving Repr,ToJson,FromJson
inductive PartRuling where
  | outside | mayCiteSalesAndUseTaxLaw | applyDefinitions | contextControls
  | refersToTax (included : Bool)
  deriving DecidableEq,Repr,ToJson
def construe (k : Construction) (q : Part) : PartRuling :=
  if !q.construingThisPart then .outside else
  match k with
  | .caption => .mayCiteSalesAndUseTaxLaw
  | .definitions => if q.contextRequiresOtherwise then .contextControls else .applyDefinitions
  | .sales => if q.contextRequiresOtherwise then .contextControls else .refersToTax (q.taxImposedByChapter == 2)
  | .use => if q.contextRequiresOtherwise then .contextControls else .refersToTax (q.taxImposedByChapter == 3)
def PartMeaning (k : Construction) (q : Part) : PartRuling → Prop
 | .outside => ¬q.construingThisPart
 | .mayCiteSalesAndUseTaxLaw => q.construingThisPart ∧ k = .caption
 | .contextControls => q.construingThisPart ∧ k ≠ .caption ∧ q.contextRequiresOtherwise
 | .applyDefinitions => q.construingThisPart ∧ k = .definitions ∧ ¬q.contextRequiresOtherwise
 | .refersToTax b => q.construingThisPart ∧ ¬q.contextRequiresOtherwise ∧
                      ((k = .use ∧ (b ↔ q.taxImposedByChapter = 3)) ∨
                       (k = .sales ∧ (b ↔ q.taxImposedByChapter = 2)))
theorem definition_scope (k : Construction) (q : Part) (v : PartRuling) :
    some (construe k q) = some v ↔ PartMeaning k q v := by
   cases k <;> cases v <;> unfold PartMeaning construe <;> grind
-- Keep the statutory list in §6019 distinct from the broader §6005.
inductive Person where
  | individual | firm | partnership | venture | llc | association | socialClub | fraternal
  | corporation | estate | trust | businessTrust | receiver | creditorsAssignee | trustee
  | bankruptcyTrustee | syndicate | unitedStates | state | county | cityAndCounty
  | municipality | district | otherStateSubdivision | residual (actsAsUnit : Bool)
  deriving Repr,ToJson,FromJson,DecidableEq
def recognized (p : Person) := p != .residual false
theorem acts_as_a_unit (p : Person) (v : Bool) :
   some (recognized p) = some v ↔ Identifies (p ≠ .residual false) v :=
   answers _ _ _ (by simp [recognized])
inductive Sense where
   | seen | weighed | measured | felt | touched | perceivedOtherwise
   deriving Repr,ToJson,FromJson,DecidableEq
structure Object where
  personalProperty : Bool
  perceptible : List Sense
  deriving Repr,ToJson,FromJson
def tangible (g : Object) := g.personalProperty && !g.perceptible.isEmpty
theorem by_sense (g : Object) (v : Bool) :
    some (tangible g) = some v ↔ Identifies (g.personalProperty ∧ ∃ s, s ∈ g.perceptible) v := by
   apply answers; cases z : g.perceptible <;> simp [tangible,z]
structure Place where
   insideExteriorLimits : Bool
   federalOwnershipOrCession : Bool
   deriving Repr,ToJson,FromJson
def inState (x : Place) := x.insideExteriorLimits
theorem federal_land (x : Place) (v : Bool) :
    some (inState x) = some v ↔ Identifies x.insideExteriorLimits v := answers _ _ _ Iff.rfl
def whenTransferred (p : Place) := inState p
theorem where_at_transfer (p : Place) (v : Bool) :
    some (whenTransferred p) = some v ↔ Identifies p.insideExteriorLimits v := federal_land p v
end TaxLaw.GoodsLaw
