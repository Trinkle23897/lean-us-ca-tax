import TaxLaw.PriorityActive
namespace TaxLaw.Priority
open Lean
open Quoted

open TaxCode.Individual
-- Calendar-year individual, independent trades only. Signed amounts
-- are AFTER §461/465/469 and item eligibility, BEFORE the service
-- exclusion. No aggregation, cooperative, REIT/PTP or prior QBI loss.
structure Activity where
  key : Nat
  tradeOrEligibleRental : Bool
  personalEmployeeServices : Bool
  conductedByC : Bool
  specifiedServices : Bool
  allocableQualified : Int
  allocableW2 : Nat
  daysAfterExtendedDeadline : Nat
  ubiaEligibleProperty : Nat
  work : Passive.Work
  deriving FromJson,ToJson,Repr

structure Schedule where
  year : Period
  filing : Filing
  taxableBeforeDeduction : Nat
  positiveNetCapitalIncludingQualifiedDividends : Nat
  businesses : List Activity
  individualCalendarIndependentTradesOnly : Bool
  amountsQbiWagesPropertyAndTimeConfirmed : Bool
  deriving FromJson,ToJson,Repr

def included (a : Activity) :=
  !QBI.outside a.personalEmployeeServices a.conductedByC a.tradeOrEligibleRental

def afterService (s : Schedule) (a : Activity) : QBI.Totals :=
  let n (x : Int) := if included a then parts s.year s.filing s.taxableBeforeDeduction a.specifiedServices x else 0
  ⟨[a.key],n a.allocableQualified,(n (QBI.wages true a.daysAfterExtendedDeadline a.allocableW2)).toNat,
    (n a.ubiaEligibleProperty).toNat,0⟩

def activePart (s : Schedule) (b : Activity) :=
  contribution s.year.year b.work (included b) (afterService s b).allowedIncome
def activeNet (s : Schedule) := (s.businesses.map (activePart s)).sum

theorem active_losses (s : Schedule) (a : Activity) (entry : included a)
    (worked : Passive.participatesIn s.year.year a.work) :
    activeNet {s with businesses := a::s.businesses} = activeNet s + (afterService s a).allowedIncome := by
  change activePart s a + activeNet s = _
  rw [activePart,(qualified_and_material _ _ _ _).2.2 entry worked,Int.add_comm]

theorem service_boundary (s : Schedule) (b : Activity) (svc : b.specifiedServices)
    (hi : s.year.start s.filing+s.year.band s.filing ≤ (s.taxableBeforeDeduction:Int)) :
    (afterService s b).allowedIncome = 0 ∧ activePart s b = 0 := by
  have c := (after_band _ _ _ b.allocableQualified hi).1
  simp [afterService,svc,c,activePart,contribution]

-- Reuse the Schedule C loss shares, independent of wage parameters.
-- Re-price only the amount constrained by wages and UBIA.
def repriced (s : Schedule) (c : QBI.Component) : QBI.Component :=
  let value := allowedWages s.year s.filing s.taxableBeforeDeduction c.positiveAfterLoss c.w2Used c.basisUsed
  {c with afterWageAndProperty := value, eligible := value - c.afterServiceExclusion.reduction}

def portions (s : Schedule) :=
  let all := s.businesses.map (afterService s)
  let gross := QBI.positive all
  let offsets := min gross (QBI.negative all)
  (QBI.split s.filing s.taxableBeforeDeduction gross offsets 0 offsets all).map (repriced s)

theorem repriced_same_2025 (s : Schedule) (r : QBI.Totals) (share : Nat) (h : s.year = .y25) :
    repriced s (QBI.column s.filing s.taxableBeforeDeduction r share) =
      QBI.column s.filing s.taxableBeforeDeduction r share := by
  unfold repriced
  rw [h]
  rfl

theorem no_extra_offsets (s : Schedule) :
    let all := s.businesses.map (afterService s)
    ((portions s).map QBI.Component.positiveAfterLoss).sum = QBI.positive all - QBI.negative all := by
  intro all
  let used := min (QBI.positive all) (QBI.negative all)
  have d := (QBI.exactly_allocated s.filing s.taxableBeforeDeduction
    (QBI.positive all) 0 used used all (by omega) (by unfold used; omega)).2
  unfold portions; rw [List.map_map]
  have eq : QBI.Component.positiveAfterLoss ∘ repriced s = QBI.Component.positiveAfterLoss := rfl
  rw [eq,d]
  unfold used; omega
end TaxLaw.Priority
