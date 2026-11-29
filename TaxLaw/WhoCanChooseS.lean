import TaxLaw.CorrectionOfElection
namespace TaxLaw.SubSLaw
open Lean
open SmallFirm
structure EntityStatus where
 asOf : California.Date
 company : Company
 electionInForce : Bool
 attributionFamilyAndClassChecked : Bool
 deriving Repr,ToJson,FromJson
def entityKind (x : EntityStatus) : Option (Bool × Bool) :=
 if x.asOf.valid && x.attributionFamilyAndClassChecked then
    let eligible:=small false x.asOf x.company
    some (eligible,eligible && x.electionInForce)
 else none
theorem domestic_small_company (x : EntityStatus) (v : Bool × Bool) :
 entityKind x=some v ↔ x.asOf.valid ∧ x.attributionFamilyAndClassChecked ∧
 (v.1=true ↔ x.company.domestic ∧ ¬x.company.bankReserveInsuranceOrDISC ∧
    x.company.stockClassesExcludingVotesAndStraightDebt=1 ∧ ¬x.company.owners.isEmpty ∧
    count x.company≤100 ∧ ∀ h∈x.company.owners,admits false x.asOf h.typeOf) ∧
 (v.2=true ↔ v.1 ∧ x.electionInForce) := by
 rcases v with ⟨a,b⟩
 have lim:small false x.asOf x.company=true ↔
    x.company.domestic ∧ ¬x.company.bankReserveInsuranceOrDISC ∧
    x.company.stockClassesExcludingVotesAndStraightDebt=1 ∧ ¬x.company.owners.isEmpty ∧
    count x.company≤100 ∧ ∀ h∈x.company.owners,admits false x.asOf h.typeOf:=by simp [small,and_assoc]
 rw [←lim]
 simp [entityKind];grind
def oneFirm : EntityStatus := ⟨⟨2025,1,1⟩,(trial 15).company,true,true⟩
inductive Parentage where
 | birth | adopted | lawfulPlacement | eligibleFoster | none
 deriving Repr,DecidableEq,ToJson,FromJson
/-- Paths back to the same ancestor. Spouses and former spouses
    and included estates use the relevant individual's path. -/
structure FamilyGroup where
 chosen : Nat
 firstFamilyHolder : Nat
 sampledOn : Nat
 pathsToAncestor : List (List Parentage)
 allFamilyLinksNow : Bool
 spousesOrTheirEstatesOnly : Bool
 deriving Repr,FromJson,ToJson
def familyDate (x : FamilyGroup) := max (max x.chosen x.firstFamilyHolder) 20041022
def closeFamily (x : FamilyGroup) := x.allFamilyLinksNow &&
 x.pathsToAncestor.all (fun p=>p.length≤6 && !p.contains .none)
def groupAsOne (x : FamilyGroup) : Option Bool :=
 if x.spousesOrTheirEstatesOnly then some true
 else if x.sampledOn==familyDate x && !x.pathsToAncestor.isEmpty then some (closeFamily x)
 else none
theorem six_on_designated_day (x : FamilyGroup) (v : Bool) :
 groupAsOne x=some v ↔
 (x.spousesOrTheirEstatesOnly ∧ v) ∨
 (¬x.spousesOrTheirEstatesOnly ∧ x.sampledOn=familyDate x ∧ x.pathsToAncestor≠[] ∧
 (v=true ↔ x.allFamilyLinksNow ∧ ∀ p∈x.pathsToAncestor,p.length≤6 ∧ Parentage.none∉p)) := by
 have h: closeFamily x=true ↔ x.allFamilyLinksNow ∧
    ∀ p∈x.pathsToAncestor,p.length≤6 ∧ Parentage.none∉p := by simp [closeFamily]
 rw [←h]
 simp [groupAsOne];grind
def descendants (n : Nat) : FamilyGroup :=
 ⟨19990101,20030512,20041022,[[],.eligibleFoster::List.replicate n .birth],true,false⟩
structure StraightDebt where
 writtenUnconditionalDemandOrSpecifiedDateSumCertain : Bool
 profitBorrowerOrSimilarInterestOrTiming : Bool
 convertible : Bool
 individualNonAlienEstatePermittedTrust : Bool
 regularActiveLender : Bool
 deriving Repr,ToJson,FromJson
def disregardedInstrument (x : StraightDebt) :=
 x.writtenUnconditionalDemandOrSpecifiedDateSumCertain && !x.profitBorrowerOrSimilarInterestOrTiming &&
 !x.convertible && (x.individualNonAlienEstatePermittedTrust || x.regularActiveLender)
theorem straight_debt_safe_harbor (x : StraightDebt) (v : Bool) :
 some (disregardedInstrument x)=some v ↔
 (v=true ↔ x.writtenUnconditionalDemandOrSpecifiedDateSumCertain ∧
 ¬x.profitBorrowerOrSimilarInterestOrTiming ∧ ¬x.convertible ∧
 (x.individualNonAlienEstatePermittedTrust ∨ x.regularActiveLender)) := by
 cases v <;>simp [disregardedInstrument] <;>grind
end TaxLaw.SubSLaw
