import TaxLaw.IncomeLitigation
namespace TaxLaw.LiteralLaw
open Lean
open California (Date)
inductive SuperiorVenue where | sacramento | losAngeles | sanFrancisco | other
  deriving Repr,DecidableEq,ToJson,FromJson
structure ResidenceCase where
  courtProcess : Process
  individual : Bool
  residenceDeficiencyProtested : Bool
  thenAppealedFTBAction : Bool
  appealFinal : Option Date
  asOf : Date
  actionFiled : Option Date
  inSuperiorCourt : SuperiorVenue
  againstFranchiseTaxBoard : Bool
  determineResidenceForNoticedYearsOnProtestGrounds : Bool
  pending : Bool
  taxBasedSolelyOnResidence : Bool
  collectionUnderJeopardyProvisions : Bool
  deriving Repr,ToJson,FromJson
def residentCase (x : ResidenceCase) :=
  x.individual && x.residenceDeficiencyProtested && x.thenAppealedFTBAction
def residenceWindow (x : ResidenceCase) (d : Date) :=
  x.appealFinal.any (fun f => f.stamp ≤ d.stamp && d.stamp ≤ (California.Statute.plusDays 60 f).stamp)
def specifiedAction (x : ResidenceCase) (d : Date) :=
  residentCase x && residenceWindow x d && x.inSuperiorCourt != .other && x.againstFranchiseTaxBoard &&
     x.determineResidenceForNoticedYearsOnProtestGrounds
def outstanding (x : ResidenceCase) :=
  x.appealFinal.isNone || residenceWindow x x.asOf ||
    (x.pending && x.actionFiled.any (specifiedAction x))
def barredProcess (p : Process) :=
  p.asksCourtToPrevent && (p.against == .state || p.against == .stateOfficer) &&
    p.fallsUnderPart && (p.which == .collect || p.which == .assess) && p.object.tax
structure ResidenceOrders where
  generalAntiInjunction : Bool
  maySeekResidenceDeterminationNow : Bool
  protectedFromCollectionOnSoleResidenceBasis : Bool
  deriving Repr,DecidableEq,ToJson
def residenceDates (x : ResidenceCase) :=
  x.asOf.valid && (!x.pending || x.actionFiled.isSome) &&
  (x.appealFinal.toList ++ x.actionFiled.toList).all (fun d => d.valid && d.stamp ≤ x.asOf.stamp)
def residenceEffect (x : ResidenceCase) : Option ResidenceOrders :=
  if residenceDates x then
    some ⟨barredProcess x.courtProcess,specifiedAction x x.asOf,
      residentCase x && x.taxBasedSolelyOnResidence && !x.collectionUnderJeopardyProvisions && outstanding x⟩
  else none
def ResidentSuit (x : ResidenceCase) (d : Date) :=
  x.individual ∧ x.residenceDeficiencyProtested ∧ x.thenAppealedFTBAction ∧
    (∃ f ∈ x.appealFinal, f.stamp ≤ d.stamp ∧ d.stamp ≤ (California.Statute.plusDays 60 f).stamp) ∧
    x.inSuperiorCourt ≠ .other ∧ x.againstFranchiseTaxBoard ∧
    x.determineResidenceForNoticedYearsOnProtestGrounds
theorem residence_remedy (x : ResidenceCase) (d : Date) :
    specifiedAction x d ↔ ResidentSuit x d := by
  cases f : x.appealFinal <;> simp [specifiedAction,residentCase,residenceWindow,ResidentSuit,f,and_assoc]
def ResidenceTerms (x : ResidenceCase) (y : ResidenceOrders) := residenceDates x ∧
    y.generalAntiInjunction = barredProcess x.courtProcess ∧
    (y.maySeekResidenceDeterminationNow ↔ ResidentSuit x x.asOf) ∧
    (y.protectedFromCollectionOnSoleResidenceBasis ↔
      residentCase x ∧ x.taxBasedSolelyOnResidence ∧ ¬x.collectionUnderJeopardyProvisions ∧
        (x.appealFinal = none ∨ residenceWindow x x.asOf ∨
          (x.pending ∧ ∃ d ∈ x.actionFiled, ResidentSuit x d)))
theorem collection_during_appeal (x : ResidenceCase) (y : ResidenceOrders) :
    residenceEffect x = some y ↔ ResidenceTerms x y := by
  have o : outstanding x ↔ x.appealFinal = none ∨ residenceWindow x x.asOf ∨
          (x.pending ∧ ∃ d ∈ x.actionFiled, ResidentSuit x d) := by
    cases a : x.actionFiled <;> simp [outstanding,a,residence_remedy,or_assoc]
  unfold ResidenceTerms; rw [←o,←residence_remedy]
  cases y; unfold residenceEffect;split <;> simp_all <;> grind
end TaxLaw.LiteralLaw
