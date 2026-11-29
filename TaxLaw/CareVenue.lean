import TaxLaw.CarePersons
namespace TaxLaw.JointCondition
open Lean
open PersonalCredit
open California (Date)
structure Service where
  recipient : Nat
  onDate : Date
  householdOrCareForGainfulWork : Bool
  paid : Nat
  inCalifornia : Bool
  outsideHome : Bool
  regularHoursClientInHomeEachDay : Nat
  overnightCamp : Bool
  paidDependentSpouseOrParentOfChild : Bool
  ownChildAgeAtEndOfServiceYear : Option Nat
  nonresidentClients : Nat
  facilityReceivedFeePaymentOrGrant : Bool
  compliesWithStateAndLocalLaw : Bool
  identity : Identity
  deriving Repr, ToJson, FromJson

def center (e : Service) := e.nonresidentClients > 6 && e.facilityReceivedFeePaymentOrGrant

def bill (ca : Bool) (p : Recipient) (e : Service) : CareEvent :=
  let k := kind ca p e.onDate
  ⟨e.paid,k == .young,k == .incapable,false,e.householdOrCareForGainfulWork,
   e.inCalifornia,e.outsideHome,e.regularHoursClientInHomeEachDay ≥ 8,e.overnightCamp,
   e.nonresidentClients,e.facilityReceivedFeePaymentOrGrant,e.compliesWithStateAndLocalLaw,
   e.paidDependentSpouseOrParentOfChild,e.ownChildAgeAtEndOfServiceYear,infoAllowed e.identity⟩

def outsideTest (k : Kind) (hours : Nat) := k == .young || (k == .incapable && hours ≥ 8)

def paidOnReturn (ca : Bool) (p : Recipient) (e : Service) :=
  if p.properTINOnCareReturn && coveredCare ca (bill ca p e) then e.paid else 0

theorem care_center (state : Bool) (p : Recipient) (e : Service) (place : center e) :
    let checks := [(17,e.compliesWithStateAndLocalLaw),
        (18,outsideTest (kind state p e.onDate) e.regularHoursClientInHomeEachDay)]
    (preview serviceCenter checks = some .falseOnly → paidOnReturn state p e = 0) ∧
    preview serviceCenter checks ≠ some .trueOnly := by
  dsimp only
  apply_list serviceCenter
  unfold center at place
  simp only [paidOnReturn,coveredCare,bill,outsideTest] at *
  grind

theorem eligible_service (ca : Bool) (p : Recipient) (s : Service) :
    0 < paidOnReturn ca p s ↔
      0 < s.paid ∧ p.properTINOnCareReturn ∧ infoAllowed s.identity ∧
      s.householdOrCareForGainfulWork ∧ !s.overnightCamp ∧
      !s.paidDependentSpouseOrParentOfChild ∧
      (∀ age, s.ownChildAgeAtEndOfServiceYear = some age → 19 ≤ age) ∧
      (ca → s.inCalifornia) ∧ (center s → s.compliesWithStateAndLocalLaw) ∧
      (kind ca p s.onDate = .young ∨ (kind ca p s.onDate = .incapable ∧
        (s.outsideHome ∨ center s → 8 ≤ s.regularHoursClientInHomeEachDay))) := by
  cases m : s.ownChildAgeAtEndOfServiceYear <;>
    simp [paidOnReturn,coveredCare,bill,excludedProvider,center,m] <;> grind

-- A second qualifying person matters even if *all* payments were
-- for the first. For this schedule status lasts all year except
-- birth / turning 13; the first possible day therefore suffices.
def eligibleYear (ca : Bool) (p : Recipient) :=
  let first := if p.born.year == 2025 then p.born else ⟨2025,1,1⟩
  p.properTINOnCareReturn && kind ca p first != .none

theorem count_second (ca : Bool) (p : Recipient) (r : List Recipient) (k : eligibleYear ca p) :
    1 + (r.filter (eligibleYear ca)).length = ((p::r).filter (eligibleYear ca)).length := by
  simp [k,Nat.add_comm]

def credited (ca : Bool) (ps : List Recipient) (s : Service) :=
  (ps[s.recipient]?).elim 0 (fun p => paidOnReturn ca p s)

theorem spent_once (ca : Bool) (ps : List Recipient) (services : List Service) :
    (services.map (credited ca ps)).sum ≤ (services.map Service.paid).sum := by
  induction services with
  | nil => simp
  | cons s xs ih =>
    simp only [List.map_cons,List.sum_cons]
    have unit : credited ca ps s ≤ s.paid := by
      unfold credited
      cases ps[s.recipient]? <;> simp [paidOnReturn]; split <;> omega
    omega
end TaxLaw.JointCondition
