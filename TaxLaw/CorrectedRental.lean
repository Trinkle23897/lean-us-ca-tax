import TaxLaw.ContinuingResident
namespace TaxLaw.FinancingLaw
open Lean
-- 26 CFR 1.103-8(b)(6). Ordinary post-issue noncompliance
-- only, corrected by issuer. Count from actual or constructive
-- discovery, whichever came first. After 60 days, never infer
-- that the reasonable period ended without a determination.
structure Repair where
 daysToCorrectionFromEarlierDiscovery? : Option Nat
 determinedReasonablePeriodDays? : Option Nat
 finallyExpiredIfUncorrected : Bool
 deriving Repr,ToJson,FromJson
def corrected (x : Repair) : Option Bool :=
 if x.determinedReasonablePeriodDays?.any (·<60) then none else
 match x.daysToCorrectionFromEarlierDiscovery? with
 | none => if x.finallyExpiredIfUncorrected then some false else none
 | some days =>
   if days≤60 then some true else
   x.determinedReasonablePeriodDays?.map fun period=>decide (days≤period)
theorem minimum_correction (x : Repair) (v : Bool) :
 corrected x=some v ↔
 (∀ p, x.determinedReasonablePeriodDays?=some p → 60≤p) ∧
 ((x.daysToCorrectionFromEarlierDiscovery?=none ∧ x.finallyExpiredIfUncorrected ∧ v=false) ∨
  ∃ d, x.daysToCorrectionFromEarlierDiscovery?=some d ∧
    ((d≤60 ∧ v=true) ∨ ∃ p, x.determinedReasonablePeriodDays?=some p ∧ (v ↔ d≤p))) := by
 cases h:x.daysToCorrectionFromEarlierDiscovery? <;> cases k:x.determinedReasonablePeriodDays? <;>
  simp [corrected,h,k,ExclusionLaw.sameAnswer v] <;>grind
theorem late_alone_unresolved (d : Nat) (h : 60<d) :
 corrected ⟨some d,none,false⟩=none := by simp [corrected];omega

-- Issued in 2025. Ordinary 40/60 election. An existing project
-- qualified at issuance and all relevant times except possibly
-- this interval. One continuing resident, already included in
-- total and omitted from the 60% count, not counted toward 50%.
structure RenterIssue where
 resident : Continuing
 otherOccupants : Issue.TenantPeriod
 cure : Repair
 bond : Issue.Subscription
 solePotentialFailureWithinPeriodAndScopeConfirmed : Bool
 deriving Repr,ToJson,FromJson
def residentCredit (x : RenterIssue) : Nat := if keepEligible x.resident then 1 else 0
def actualRental (x : RenterIssue) : Development :=
 let q:=x.otherOccupants
 let k:={q with countedAtOrBelowSixty:=q.countedAtOrBelowSixty+residentCredit x}
 ⟨true,true,false,0,0,true,[k]⟩
def preservesStatus (x : RenterIssue) : Option Bool :=
 if allocation142 (actualRental x) then some true else corrected x.cure
-- The supplied periods represent the previously verified 40/60
-- project. The additional interval only modifies the remaining
-- qualification tests. If the breach persists, status is lost
-- from the issuance date.
def updatedBond (x : RenterIssue) (ok : Bool) : Issue.Subscription :=
 {x.bond with facility:={x.bond.facility with remainingClassRequirementsMet:=ok}}
def rentalOperator (x : RenterIssue) : Operator :=
 ⟨true,false,x.bond.failedAnnualRentalCertification,x.bond.reasonableCauseNoWillfulNeglect⟩
def otherPeriods : Issue.Facility → Bool
 | .residential false false _ => true
 | _ => false
def scopeRental (x : RenterIssue) :=
 x.solePotentialFailureWithinPeriodAndScopeConfirmed && otherPeriods x.bond.facility.kind &&
 x.otherOccupants.countedAtOrBelowHalf≤x.otherOccupants.countedAtOrBelowSixty &&
 x.otherOccupants.countedAtOrBelowSixty<x.otherOccupants.units &&
 !x.resident.deepRentSkewProject && x.resident.metLimitAtOccupancyOrEarlierDetermination &&
 Issue.valid x.bond && Alt.isPrivate x.bond.use141 && Alt.exempt103 (Issue.debt x.bond)
structure OccupiedIssue where
 countTenant : Bool
 metDuringInterval : Bool
 statusPreserved : Bool
 investor : Issue.Effects
 deriving Repr,ToJson
def recordIssue (x : RenterIssue) (p : Bool) (i : Issue.Effects) : OccupiedIssue :=
 ⟨keepEligible x.resident,allocation142 (actualRental x),p,i⟩
def exampleTenant (income : Nat) (repair : Repair := ⟨none,none,true⟩) (missed : Bool := false) : RenterIssue :=
 -- No §42 credit. A distinct building in the same project counts.
 ⟨{nextUnit income false with credit42Allowed:=false},⟨100,12,39⟩,repair,Issue.rent 200000 40 missed true,true⟩
end TaxLaw.FinancingLaw
