import TaxLaw.AdversePermitDecisions
namespace TaxLaw.RetailTransactionsLaw
open Lean
open Permits

structure Unlicensed where
   carriesOnAsInStateSeller : Bool
   permitRequired : Bool
   allRequiredPermitsValidNeitherSuspendedNorRevoked : Bool
   corporation : Bool
   deriving Repr,ToJson,FromJson

def offense (q : Unlicensed) :=
    let seller := q.carriesOnAsInStateSeller && q.permitRequired &&
        !q.allRequiredPermitsValidNeitherSuspendedNorRevoked
    (seller,seller && q.corporation)

theorem seller_and_each_officer (q : Unlicensed) (v : Bool × Bool) :
    some (offense q)=some v ↔
       (v.1 ↔ q.carriesOnAsInStateSeller ∧ q.permitRequired ∧
           ¬q.allRequiredPermitsValidNeitherSuspendedNorRevoked) ∧
       (v.2 ↔ v.1 ∧ q.corporation) := by
    cases v; simp [offense];grind

def validTransfer (p : Predecessor) :=
   p.transfer.valid2025 && p.retainedUltimateBps≤10000 &&
     !p.debts.any (fun i => !i.byTransferee.valid || i.byTransferee.stamp<p.transfer.stamp)

def transferExposure (p : Predecessor) : Option Liability :=
    (Permits.transferred p).toOption

theorem old_permit_exposure (p : Predecessor) (v : Liability) :
    transferExposure p=some v ↔ validTransfer p ∧
      v.licensedPriorHolderOwesCents=exposure p ∧ (v.quartersLimited ↔ p.retainedUltimateBps<8000) ∧
       v.counted=p.debts.map (included p) := by
    simp only [transferExposure,Permits.transferred]
    split
    · change (none : Option Liability)=_ ↔ _
      simp [validTransfer] at *; grind
    · cases v; simp [validTransfer,Except.toOption,Pure.pure,Except.pure] at *;grind

theorem control_extends_window (p : Predecessor) (i : Incurrence) :
    included p i ↔ p.failedToSurrender ∧ p.knewOrShouldKnowPermitUsed ∧
       p.transfer.stamp≤i.byTransferee.stamp ∧
       (p.retainedUltimateBps≥8000 ∨ quarterIndex i.byTransferee ≤ quarterIndex p.transfer+3) := by
    simp [included];grind

structure DormantSeller where
    actuallyActive : Bool
    holdsPermit : Bool
    knowinglyIssuesCertificateWhileInactive : Bool
    forGainOrEvasion : Bool
    taxOtherwiseDueCents : Nat
    reportingQuarterDay : California.Date
    deriving Repr,ToJson,FromJson

def monthEndAfterQuarter (d : California.Date) : Nat :=
   if d.month≤3 then d.year*10000+430 else if d.month≤6 then d.year*10000+731
   else if d.month≤9 then d.year*10000+1031 else (d.year+1)*10000+131

def certificatePenalty (p : DormantSeller) :=
    !p.actuallyActive && p.knowinglyIssuesCertificateWhileInactive && p.forGainOrEvasion

/-- Separate from the §6094.5 penalty. Interest runs monthly or
    fractionally through payment, using the rates in §6591.5. -/
structure ConsequenceOfInactivity where
    surrenderImmediatelyAndRevocationPermitted : Bool
    taxCents : Nat
    additionalPenaltyCents : Nat
    modifiedRateInterestStart : Option Nat
    deriving Repr,ToJson,DecidableEq

def chargeForInactivity (s : DormantSeller) : ConsequenceOfInactivity :=
   let a := s.taxOtherwiseDueCents
   ⟨s.holdsPermit,a,max 50000 ((a+5)/10),some (monthEndAfterQuarter s.reportingQuarterDay)⟩

def inactiveSeller (s : DormantSeller) :=
    if !s.reportingQuarterDay.valid then none
    else if certificatePenalty s then some (chargeForInactivity s)
    else some ⟨!s.actuallyActive && s.holdsPermit,0,0,none⟩

theorem surrender_separate_from_misuse (s : DormantSeller) (v : ConsequenceOfInactivity) :
    inactiveSeller s=some v ↔ s.reportingQuarterDay.valid ∧
     (v.surrenderImmediatelyAndRevocationPermitted ↔ ¬s.actuallyActive ∧ s.holdsPermit) ∧
     (if certificatePenalty s then v.taxCents=s.taxOtherwiseDueCents ∧
          v.additionalPenaltyCents=max 50000 ((s.taxOtherwiseDueCents+5)/10) ∧
          v.modifiedRateInterestStart=some (monthEndAfterQuarter s.reportingQuarterDay)
      else v.taxCents=0 ∧ v.additionalPenaltyCents=0 ∧ v.modifiedRateInterestStart=none) := by
    cases v; simp [inactiveSeller,certificatePenalty,chargeForInactivity];grind
end TaxLaw.RetailTransactionsLaw
