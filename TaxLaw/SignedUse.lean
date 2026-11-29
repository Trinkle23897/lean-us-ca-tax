import TaxLaw.InventoryJoint
namespace TaxLaw.Sections
open Lean
open Charity
structure Signed where
  officerWritingUnderPerjury : Bool
  certifiesRelated : Bool
  certifiesSubstantial : Bool
  describesUseAndHowFurthered : Bool
  statesOriginalIntent : Bool
  certifiesNowImpossibleOrInfeasible : Bool
  deriving Repr,ToJson,FromJson

def description (ca : Bool) (s : Signed) :=
  s.certifiesRelated && (ca || s.certifiesSubstantial) && s.describesUseAndHowFurthered
def frustrated (s : Signed) := s.statesOriginalIntent && s.certifiesNowImpossibleOrInfeasible
def preserves (ca : Bool) (s : Signed) :=
  certification s.officerWritingUnderPerjury (description ca s) (frustrated s)

theorem national_statement (s : Signed) :
    Lists.read (.logic .allOf) [178,179]
      (OrdinaryBase.evidenceFor [(178,s.certifiesRelated && s.certifiesSubstantial),
        (179,s.describesUseAndHowFurthered)]) = .resolved (.test (.condition (description false s))) ∧
    Lists.read (.logic .allOf) [181,182]
      (OrdinaryBase.evidenceFor [(181,s.statesOriginalIntent),
        (182,s.certifiesNowImpossibleOrInfeasible)]) = .resolved (.test (.condition (frustrated s))) := by
  constructor <;> evaluate_group <;> rfl

theorem state_statement (s : Signed) :
    Lists.read (.logic .anyOf) [12,13]
      (OrdinaryBase.evidenceFor [(12,description true s),(13,frustrated s)]) =
         .resolved (.test (.condition (description true s || frustrated s))) ∧
    (preserves false s → preserves true s) ∧
    (preserves true s ∧ ¬preserves false s ↔
      s.officerWritingUnderPerjury ∧ s.certifiesRelated ∧ s.describesUseAndHowFurthered ∧
      ¬s.certifiesSubstantial ∧ ¬frustrated s) := by
  refine ⟨?_,?_⟩
  · evaluate_group
  · simp [preserves,certification,description];grind

def preservedAnimal (art animal recreates containsPart : Bool) := art && animal && recreates && containsPart
def taxidermyBasis (statutoryArt preparedOrPaid : Bool) (prep usual : Nat) :=
  if statutoryArt && preparedOrPaid then prep else usual
theorem mounted_state (a r c t : Bool) (n b : Nat) :
    Lists.read (.logic .allOf) [16,17,18]
       (OrdinaryBase.evidenceFor [(16,a),(17,r),(18,c)]) =
       .resolved (.test (.condition (preservedAnimal true a r c))) ∧
    taxidermyBasis (preservedAnimal t a r c) false n b = b := by
  constructor
  · evaluate_group; simp [preservedAnimal,Bool.and_assoc]
  · simp [taxidermyBasis]
theorem mounted_us (a r c : Bool) (n b : Nat) :
    Lists.read (.logic .allOf) [290,291,292]
       (OrdinaryBase.evidenceFor [(290,a),(291,r),(292,c)]) =
       .resolved (.test (.condition (preservedAnimal true a r c))) ∧
    taxidermyBasis (preservedAnimal true true true true) true n b = n := by
  constructor
  · evaluate_group; simp [preservedAnimal,Bool.and_assoc]
  · rfl
end TaxLaw.Sections
