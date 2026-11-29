import TaxLaw.IncorporationAndSpecialBars
namespace TaxLaw.ConstructionLaw
open Lean
open California (Date)
open Conform (Election Choice)
theorem state_specific_choices (x : Election) (v : Choice) :
  some (Conform.decided x)=some v ↔
   let deemed := x.allowedHere ∧ x.correspondingFederalProvisionApplies ∧ x.properUS ∧
                    ¬x.overridesDeemedElection
   (v.regularFederalTreatmentDeemed=true ↔ deemed ∧ ¬v.distinctTreatmentAllowed) ∧
   (v.mustSupplyRequestedCopy=true ↔ x.copyRequested ∧ deemed) ∧
   (v.distinctTreatmentAllowed=true ↔ x.allowedHere ∧ x.separateFTBProperlyFiled ∧
      (x.differentTreatmentRequested ∨ ¬x.properUS) ∧
      (x.choiceForPeriodBeforeBecomingSubject → x.correspondingFederalProvisionApplies →
       x.distinctExpresslyAuthorized)) := by
  cases v
  simp only [Conform.decided,Conform.mayChange,Option.some.injEq,Choice.mk.injEq]
  rw [Bool.eq_iff_iff (a:= _ && !_),Bool.eq_iff_iff (a:=_ && x.separateFTBProperlyFiled),
      Bool.eq_iff_iff (a:=_ && x.copyRequested)]
  simp only [Bool.not_eq_true',Bool.and_eq_true,Bool.or_eq_true,Bool.eq_false_iff]
  grind

inductive Stage where
 | final | temporary | proposed | other
 deriving DecidableEq,Repr,ToJson,FromJson
structure Regulation where
  issuedBySecretary : Bool
  issuance : Stage
  conflictsWithStatePart : Bool
  conflictsWithFTBRule : Bool
  deriving Repr,ToJson,FromJson
def replaces (x : Regulation) :=
 x.issuedBySecretary && Conform.regulation (x.issuance == .final || x.issuance == .temporary)
   (x.conflictsWithStatePart || x.conflictsWithFTBRule)
theorem nonconflicting (x : Regulation) (v : Bool) :
 some (replaces x)=some v ↔
  (v=true ↔ x.issuedBySecretary ∧ x.issuance∈[.temporary,.final] ∧
    ¬x.conflictsWithStatePart ∧ ¬x.conflictsWithFTBRule) := by
  simp [replaces,Conform.regulation];grind
def periodLimit (q : Bool × Nat) := Conform.limitationPeriod q.1 q.2
theorem only_limitations (q : Bool × Nat) (v : Nat) :
 some (periodLimit q)=some v ↔
   ((q.1 ∧ q.2=3 ∧ v=4) ∨ ((¬q.1 ∨ q.2≠3) ∧ v=q.2)) := by
   simp [periodLimit,Conform.limitationPeriod];grind
/-- Operative and inoperative dates on or after the cutoff. Enactment
    still has to pass the adoption test. The end is exclusive. -/
structure StartsAndEnds where
 alreadyIncorporated : Bool
 noSpecificDifference : Bool
 forYear : Nat
 event : Date
 begins : Date
 noLongerOperative : Option Date
 deriving Repr,ToJson,FromJson
def matchesPeriod (q : StartsAndEnds) : Option Bool := do
 let d ← California.Construction.specifiedDate q.forYear
 if !q.alreadyIncorporated || !q.noSpecificDifference || !q.event.valid || !q.begins.valid ||
    d.stamp > q.begins.stamp ||
    !q.noLongerOperative.all (fun t => t.valid && t.stamp ≥ q.begins.stamp) then none
 else some (q.begins.stamp ≤ q.event.stamp && q.noLongerOperative.all (q.event.stamp < ·.stamp))
theorem operative_changes (x : StartsAndEnds) (v : Bool) :
 matchesPeriod x=some v ↔ x.alreadyIncorporated ∧ x.noSpecificDifference ∧
   x.event.valid ∧ x.begins.valid ∧
   (∃ d, datesAt x.forYear=[d] ∧ d.stamp≤x.begins.stamp) ∧
   (∀ z, x.noLongerOperative=some z → z.valid ∧ x.begins.stamp≤z.stamp) ∧
   (v=true ↔ x.begins.stamp≤x.event.stamp ∧
             ∀ z, x.noLongerOperative=some z → x.event.stamp<z.stamp) := by
 simp only [←one_cutoff]
 cases k:California.Construction.specifiedDate x.forYear <;>
   cases e:x.noLongerOperative <;> cases v <;>simp [matchesPeriod,k,e,and_assoc] <;>grind
end TaxLaw.ConstructionLaw
