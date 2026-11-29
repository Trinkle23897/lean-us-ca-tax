import TaxLaw.MonthsWithoutCompliance
namespace TaxLaw.AnnualTaxLaw
open Lean
open Expense
/-- Findings by the competent housing agency, including applicable
    extensions and any exemption as a foreclosing lender. -/
def Hazard (v : Housing) :=
  ¬v.solelyChangedStandardNoSubstantialDanger ∧
    (v.agencyFindings = .employeeHousingExpired ∨
     (v.sixMonthsAndNoticeDeadlinePassedOrNoGoodFaithEffort ∧
      (v.agencyFindings = .occupiedRentalViolation ∨
        ∃ days, v.agencyFindings = .vacant days true false ∧ 90≤days)))

theorem includes_vacant_at_ninety (v : Housing) :
    substandard v ↔ Hazard v := by
   cases h : v.agencyFindings <;> simp [substandard,Hazard,h,and_assoc];grind

def Held (v : Housing) :=
    Hazard v ∧ (v.solelyNaturalDisasterNoMoreThanThreeYears ∨
      v.financedRepairsStarted ∨ v.qualifiesForGeographicFinancingRefusal ∨ v.appeal=.pending)

def noticeResult (v : Housing) :=
   if housingOK v then some (notifyFTB v, if unresolved v then none else some (eachMonth (violation v)))
   else none

theorem release_hold_or_refer (x : Housing) (v : Bool × Option (List Nat)) :
    noticeResult x = some v ↔ housingOK x ∧
       (v.1 ↔ Hazard x ∧ ¬Held x ∧ x.appeal≠.reversed) ∧
       (Held x → v.2=none) ∧ (¬Held x → v.2=some (eachMonth (violation x))) := by
  obtain ⟨b,ns⟩ := v
  have h : unresolved x ↔ Held x := by
    simp [unresolved,noForward,Held,←includes_vacant_at_ninety];grind
  have k : notifyFTB x ↔ Hazard x ∧ ¬Held x ∧ x.appeal≠.reversed := by
    cases a : x.appeal <;> simp [notifyFTB,noForward,Held,←includes_vacant_at_ninety,a] <;> grind
  rw [←k,←h]
  cases b <;> simp [noticeResult] <;> grind

theorem overlapping_month_once (a b : Nat → Bool) :
    (affected a b).Nodup ∧ ∀ n, n ∈ affected a b ↔ n ∈ eachMonth a ∨ n ∈ eachMonth b := by
  constructor
  · unfold affected eachMonth
    exact List.Pairwise.map (R := (· ≠ ·)) (·+1) (by intro i j h; omega) (List.nodup_range.filter _)
  · intro i
    simp [affected,count_from_first_day];grind

def screened (x : Rent) :=
   x.californiaAndNoticeAndOwnershipAndPeriodConfirmed &&
   !x.information.any (fun v => !noticeOK v || (x.corporation && v.excusedForReasonableCauseWithoutWillfulNeglect)) &&
   !x.citation.any (fun v => !housingOK v || unresolved v)

def Periods (x : Rent) (r : Expense.Result) :=
   let a := fun m => x.information.any (fun p => omitted p m)
   let b := fun m => x.citation.any (fun p => violation p m)
   r.informationMonths=eachMonth a ∧ r.citationMonths=eachMonth b ∧
   r.restrictedMonths=affected a b ∧
   r.denied=min x.interestTaxDepreciationAmortization
      ((x.interestTaxDepreciationAmortization*r.restrictedMonths.length+6)/12) ∧
   r.denied+r.remaining=x.interestTaxDepreciationAmortization

def monthsResult (co : Bool) (x : Rent) :=
   if co == x.corporation then (rentalBar x).toOption else none

theorem twelve_month_addback (co : Bool) (x : Rent) (v : Expense.Result) :
    monthsResult co x=some v ↔ x.corporation=co ∧ screened x ∧ Periods x v := by
   obtain ⟨a,b,c,e,d⟩ := v
   unfold monthsResult
   by_cases fits : co=x.corporation
   · simp only [fits,beq_self_eq_true,ite_true,true_and]
     unfold rentalBar
     split
     · change none = some _ ↔ _
       simp [screened];grind
     · change some _ = some _ ↔ _
       simp [Periods,screened];grind
   · simp [fits,Ne.symm fits]

def affectedTenancy (co : Bool) (days : Nat) := {dwelling days with corporation := co}
def written := (dwelling 90).information.get (by decide)
def cited (days : Nat) := (dwelling days).citation.get (by rfl)
end TaxLaw.AnnualTaxLaw
