import TaxLaw.BusinessAppraisal
import TaxLaw.TaxProcedureDecisions
namespace TaxLaw.RealEstateLaw
open Lean
open TaxLaw.ReturnsAndCollectionLaw (resolve permits Resolution casesFor resolve_by_cases prescribed_effect)
open Parcel (Delinquent)
open California (Date)
deriving instance Repr, ToJson, FromJson for Delinquent

structure LienAtIssue where
  lienOnProperty : Bool
  includedInDefault : Bool
  nowBetweenNewLienAndSameYearDefault : Bool
  attachedAtThatNewLien : Bool
  deriving Repr, ToJson, FromJson

def currentTax (s : LienAtIssue) :=
  s.lienOnProperty && !s.includedInDefault &&
   !(s.nowBetweenNewLienAndSameYearDefault && s.attachedAtThatNewLien)

inductive LienPoint where
  | defaultDue (liensAtDeclaration : Nat) (otherUnpaidYears : List Delinquent)
  | newTax (s : LienAtIssue)
  | currentRoll (liensOnIncludedProperty : List LienAtIssue)
  | oldWords (realtyLien inLegalDefault declared removed : Bool)
  | valueAt (generalLevy : Bool) (fiscalStart : Nat) (specialLienDate : Option Date)
  deriving Repr, ToJson, FromJson

inductive LienConclusion where
  | outside
  | amount (value : Nat)
  | currentTax (yes : Bool)
  | currentRoll (yes : Bool)
  | taxSoldOrDeededToState (defaulted : Bool)
  | assessAt (lienDay : Date)
  deriving Repr, ToJson, DecidableEq

def applyLienDefinition : String → LienPoint → Option (Resolution LienConclusion)
  | "123",.defaultDue taxes rest =>
    some (.onlyWhen true .outside (.amount (taxes+(rest.map Parcel.alsoDue).sum)))
  | "124",.newTax s =>
    some (.onlyWhen (currentTax s) (.currentTax false) (.currentTax true))
  | "125",.currentRoll taxes =>
    some (.onlyWhen (taxes.any currentTax) (.currentRoll false) (.currentRoll true))
  | "126",.oldWords lien byLaw declared released =>
    some ⟨lien && byLaw && declared,released,.taxSoldOrDeededToState false,
                             .taxSoldOrDeededToState true,.taxSoldOrDeededToState false⟩
  | "401.3",.valueAt applies yr special => do
    guard (yr==2025 && special.all Date.valid)
    return .onlyWhen applies .outside (.assessAt (special.getD ⟨yr,1,1⟩))
  | _,_ => none

theorem lien_in_new_interval (s : LienAtIssue) :
    currentTax s ↔ s.lienOnProperty ∧ s.includedInDefault=false ∧
      ¬(s.nowBetweenNewLienAndSameYearDefault ∧ s.attachedAtThatNewLien) := by
  simp [currentTax,and_assoc]
  grind

theorem roll_by_lien (ts : List LienAtIssue) :
    ts.any currentTax ↔ ∃ s ∈ ts, s.lienOnProperty ∧ s.includedInDefault=false ∧
                     ¬(s.nowBetweenNewLienAndSameYearDefault ∧ s.attachedAtThatNewLien) := by
  simp [List.any_eq_true,lien_in_new_interval]

theorem unassessed_after_public_acquisition (v : Nat) :
    Parcel.alsoDue ⟨true,none,true,v⟩=0 ∧ Parcel.alsoDue ⟨true,none,false,v⟩=v := ⟨rfl,rfl⟩

theorem land_tax_status (k : String) (x : LienPoint) (v : LienConclusion) :
    resolve (applyLienDefinition k) x=some v ↔ permits (applyLienDefinition k) x v :=
  prescribed_effect (applyLienDefinition k) x v
end TaxLaw.RealEstateLaw
