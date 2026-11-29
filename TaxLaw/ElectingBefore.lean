import TaxLaw.EligibilityForDisaster
namespace TaxLaw.DamageLaw
open Lean
open California
-- 26 CFR 1.165-11. Nominal deadlines, no extraordinary
-- postponement or §7503 calendar adjustment. 2025 loss.
structure FederalElection where
 inAreaAndAttributableToStaffordDeclaration : Bool
 statutoryDueWithoutExtension : Date
 completeOriginalOrAmendedPrecedingReturn : Option Date
 inconsistentCurrentClaim : Bool
 removedFromDisasterYear : Option Date
 currentReturnRevoking : Option Date
 removedFromPreviousYear : Option Date
 lossForEntireDisaster : Nat
 unreimbursedAsOfElection : Nat
 deriving Repr,FromJson,ToJson
def dueElect (x : FederalElection) := ISO.afterMonths x.statutoryDueWithoutExtension 6
def dueRevoke (x : FederalElection) := Statute.plusDays 90 (dueElect x)
def submittedBy (d : Date) (e : Option Date) := e.any (fun t=>t.stamp≤d.stamp)
theorem date_recorded (d : Date) (e : Option Date) :
 submittedBy d e ↔ ∃ t,e=some t ∧ t.stamp≤d.stamp := by cases e <;>simp [submittedBy]
def effectiveEarly (x : FederalElection) :=
 x.inAreaAndAttributableToStaffordDeclaration &&
 x.completeOriginalOrAmendedPrecedingReturn.any (fun t=> t.stamp≤(dueElect x).stamp &&
   (!x.inconsistentCurrentClaim || submittedBy t x.removedFromDisasterYear))
def revoked (x : FederalElection) :=
 effectiveEarly x && x.currentReturnRevoking.any (fun t=>
   submittedBy t x.completeOriginalOrAmendedPrecedingReturn && t.stamp≤(dueRevoke x).stamp &&
   submittedBy t x.removedFromPreviousYear)
def validFilingDates (x : FederalElection) :=
 2025≤x.statutoryDueWithoutExtension.year && x.statutoryDueWithoutExtension.valid &&
 (dueElect x).valid &&
 [x.completeOriginalOrAmendedPrecedingReturn,x.removedFromDisasterYear,x.currentReturnRevoking,
   x.removedFromPreviousYear].all (·.all (fun d=>d.valid && d.year≥2025))
structure Timing where
 effectiveOnFirstElection : Bool
 revokedWithTimelyRemoval : Bool
 priorYearAndMost : Option (Nat × Nat)
 deriving DecidableEq,Repr,ToJson
def transferLoss (x : FederalElection) : Option Timing :=
 if !validFilingDates x then none else
 let covered:Disaster.Election:=⟨x.inAreaAndAttributableToStaffordDeclaration,
    effectiveEarly x && !revoked x,2025,x.lossForEntireDisaster,x.unreimbursedAsOfElection⟩
 some ⟨effectiveEarly x,revoked x,Disaster.earlier covered⟩
def ElectionCriteria (x : FederalElection) (v : Timing) :=
 validFilingDates x ∧
 (v.effectiveOnFirstElection ↔ x.inAreaAndAttributableToStaffordDeclaration ∧
    ∃ d,x.completeOriginalOrAmendedPrecedingReturn=some d ∧
       d.stamp≤(dueElect x).stamp ∧ (x.inconsistentCurrentClaim → submittedBy d x.removedFromDisasterYear)) ∧
 (v.revokedWithTimelyRemoval ↔ v.effectiveOnFirstElection ∧ ∃ t,x.currentReturnRevoking=some t ∧
    t.stamp≤(dueRevoke x).stamp ∧ submittedBy t x.completeOriginalOrAmendedPrecedingReturn ∧
    submittedBy t x.removedFromPreviousYear) ∧
 v.priorYearAndMost=(if ¬v.effectiveOnFirstElection ∨ v.revokedWithTimelyRemoval then none
                    else some (2024,min x.lossForEntireDisaster x.unreimbursedAsOfElection))
theorem remove_before_filing (x : FederalElection) (v : Timing) :
 transferLoss x=some v ↔ ElectionCriteria x v := by
 have a:effectiveEarly x ↔ x.inAreaAndAttributableToStaffordDeclaration ∧
    ∃ d,x.completeOriginalOrAmendedPrecedingReturn=some d ∧
       d.stamp≤(dueElect x).stamp ∧ (x.inconsistentCurrentClaim → submittedBy d x.removedFromDisasterYear) := by
    cases q:x.completeOriginalOrAmendedPrecedingReturn <;>simp [effectiveEarly,q] <;>grind
 have b:revoked x ↔ effectiveEarly x ∧ ∃ t,x.currentReturnRevoking=some t ∧
    t.stamp≤(dueRevoke x).stamp ∧ submittedBy t x.completeOriginalOrAmendedPrecedingReturn ∧
    submittedBy t x.removedFromPreviousYear := by
    cases t:x.currentReturnRevoking <;>simp [revoked,t,and_comm,and_left_comm,and_assoc]
 have need:effectiveEarly x → x.inAreaAndAttributableToStaffordDeclaration:=fun y=>(a.mp y).1
 unfold ElectionCriteria
 rw [←a]
 cases v
 simp only [transferLoss,Disaster.earlier]
 generalize (∃ t,x.currentReturnRevoking=some t ∧
    t.stamp≤(dueRevoke x).stamp ∧ submittedBy t x.completeOriginalOrAmendedPrecedingReturn ∧
    submittedBy t x.removedFromPreviousYear)=flag at *
 clear a
 grind
def april (removeDay : Nat) : FederalElection :=
 ⟨true,⟨2026,4,15⟩,some ⟨2026,10,15⟩,true,some ⟨2026,10,removeDay⟩,none,none,40000,33000⟩
def rescind (day : Nat) : FederalElection :=
 {april 15 with currentReturnRevoking:=some ⟨2027,1,day⟩,removedFromPreviousYear:=some ⟨2027,1,5⟩}
end TaxLaw.DamageLaw
