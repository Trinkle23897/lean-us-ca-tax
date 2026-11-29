import TaxLaw.SmallCorporation

namespace TaxLaw.SmallFirm
open Lean SourceReading
open California (Date)

/-- Form 2553 instructions. End two months just before the matching
    day. If that day does not exist, use the end of that month. -/
def cut (start : Date) :=
  let next := ISO.afterMonths start 2
  let first := if next.valid then next else ISO.afterMonths {start with day := 1} 3
  California.Statute.plusDays 14 first

def barred (intervals : Option Nat) (permission : Bool) :=
  !permission && intervals.any (· < 5)

inductive Status where
  | invalid | thisYear | earliestNextYear | examine
  deriving Repr, DecidableEq, ToJson

structure Filing where
  company : Company
  taxYearBegins : Date
  previousYearBegins : Option Date
  filed : Date
  earlierInYearSmallAndAllPriorConsents : Bool
  lateReliefApproved : Bool
  taxableYearsSincePreviousTermination : Option Nat
  reelectPermission : Bool
  closedDays : List Date
  classificationsOwnershipAndPriorReview : Bool
  deriving Repr, FromJson, ToJson

def effect (x : Filing) (last : Date) : Status :=
  let start := x.taxYearBegins
  let first := x.previousYearBegins.getD start
  if !x.classificationsOwnershipAndPriorReview then .examine
  else if x.filed.stamp < first.stamp || !small false x.filed x.company ||
     !x.company.owners.all Owner.allConsent || barred x.taxableYearsSincePreviousTermination x.reelectPermission
  then .invalid
  else if (x.filed.stamp ≥ start.stamp && !x.earlierInYearSmallAndAllPriorConsents) ||
     (last.stamp < x.filed.stamp && !x.lateReliefApproved)
  then .earliestNextYear else .thisYear

def grossExcess (hasEP : Bool) (gross passive : Nat) :=
  hasEP && 4*passive > gross
def terminatesAfterYear (hadTwoYears hasEP : Bool) (gross passive : Nat) :=
  hadTwoYears && grossExcess hasEP gross passive

structure Revocation where
  shares : Nat
  consent : Nat
  made : Nat
  lastRetroactive : Nat
  requestedEffective : Option Nat
  yearBegins : Nat
  nextBegins : Nat

def revoke (x : Revocation) :=
  if x.consent > x.shares || x.consent*2 ≤ x.shares then none else
  match x.requestedEffective with
  | some day => if day ≥ x.made then some day else none
  | none => some (if x.made ≤ x.lastRetroactive then x.yearBegins else x.nextBegins)

inductive Act where
  | elect (file : Filing) (due : Date)
  | revoke (order : Revocation)
  | lostEligibility (today : Nat) (inadvertenceReliefGranted : Bool)
  | threeConsecutive (hadTwo ep : Bool) (gross passive firstOfNext : Nat)

def change : Act → Status ⊕ Option Nat
  | .elect file due => .inl (effect file due)
  | .revoke order => .inr (revoke order)
  | .lostEligibility d relief => .inr (if relief then none else some d)
  | .threeConsecutive two ep g p next => .inr (if terminatesAfterYear two ep g p then some next else none)
def sChoice : Article "US:1362" := ⟨direct (fun _ => true) change⟩

theorem revocation_half (e : Revocation) (h : 2*e.consent ≤ e.shares) :
    revoke e = none := by
  have k : e.consent*2 ≤ e.shares := by omega
  simp [revoke,k]

theorem unconfirmed (x : Filing) (d : Date) (v : !x.classificationsOwnershipAndPriorReview) :
    effect x d = .examine := by simp_all [effect]

structure Result where
  counted : Nat
  qualifiedAtFiling : Bool
  ordinaryLastDayStamp : Nat
  lastBusinessDayStamp : Nat
  effective : Status
  california2025SIfContinued : Bool
  deriving Repr, DecidableEq, ToJson

def status (x : Filing) : Except String Result := do
  let start := x.taxYearBegins
  let nominal := cut start
  if !x.classificationsOwnershipAndPriorReview || !start.valid2025 || !x.filed.valid ||
     x.filed.year > 2025 || x.company.owners.isEmpty || x.company.owners.length > 250 ||
     !x.closedDays.all Date.valid || x.previousYearBegins.any (fun d => !d.valid || d.stamp ≥ start.stamp) then
    throw "Review actual first taxable period, election, all owners, applicable holidays and relief"
  if x.company.owners.any (fun m => match m.typeOf with
    | .grantorAfterDeathOrStockFromWill t => !t.valid || !(ISO.afterMonths t 24).valid
    | _ => false) then throw "Review date or trust anniversary"
  let some due := Returns.following nominal x.closedDays | throw "Check holidays"
  let valid := small false x.filed x.company
  if valid != small true x.filed x.company then throw "Reconcile CA exempt organization or trust status"
  let starts := effect x due
  return ⟨count x.company,valid,nominal.stamp,due.stamp,starts,starts == .thisYear⟩

def trial (march : Nat) (oldConsent := true) : Filing :=
  ⟨⟨true,false,1,[⟨.individual false,1,true⟩]⟩,⟨2025,1,1⟩,none,⟨2025,3,march⟩,
    oldConsent,false,none,false,[],true⟩

theorem short_deadline :
    (cut ⟨2025,1,7⟩).stamp = 20250321 ∧
    (cut ⟨2025,11,8⟩).stamp = 20260122 ∧
    (cut ⟨2025,12,31⟩).stamp = 20260315 := by decide +kernel

end TaxLaw.SmallFirm
