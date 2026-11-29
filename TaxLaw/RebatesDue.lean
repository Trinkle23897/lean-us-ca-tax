import TaxLaw.DebtServiceFund
namespace TaxLaw.BondLaw
open Lean
structure Installment where
 issued : California.Date
 previousComputationOrIssue : California.Date
 calculationOrDischarge : California.Date
 final : Bool
 taxAndRevenueAnticipation : Bool
 laterAuthorizedDueDate? : Option California.Date
 rebateNow : Nat
 paymentsCreditedAtCurrentValue : Nat
 paidOn : California.Date
 deriving Repr,FromJson,ToJson
def normallyDue (x : Installment) :=
 let ordinary:=Home.ordinal x.calculationOrDischarge+60
 if x.taxAndRevenueAnticipation && x.final then max ordinary (Home.ordinal (ISO.afterMonths x.issued 8)) else ordinary
def byDate (x : Installment) :=
 max (normallyDue x) ((x.laterAuthorizedDueDate?.map Home.ordinal).getD 0)
def enoughPaid (x : Installment) (paid : Nat) :=
 if x.final then decide (x.rebateNow≤paid) else decide (9*x.rebateNow≤10*paid)
def payment148 (x : Installment) :=
 x.calculationOrDischarge.stamp≤(ISO.afterMonths x.previousComputationOrIssue 60).stamp &&
 Home.ordinal x.paidOn≤byDate x && enoughPaid x x.paymentsCreditedAtCurrentValue
theorem final_installment (x : Installment) (v : Bool) :
 some (payment148 x)=some v ↔ (v ↔
 x.calculationOrDischarge.stamp≤(ISO.afterMonths x.previousComputationOrIssue 60).stamp ∧
 (Home.ordinal x.paidOn≤Home.ordinal x.calculationOrDischarge+60 ∨
 (x.taxAndRevenueAnticipation ∧ x.final ∧ Home.ordinal x.paidOn≤Home.ordinal (ISO.afterMonths x.issued 8)) ∨
 (∃ d,x.laterAuthorizedDueDate?=some d ∧ Home.ordinal x.paidOn≤Home.ordinal d)) ∧
 (if x.final then x.rebateNow≤x.paymentsCreditedAtCurrentValue
 else (9*x.rebateNow+9)/10≤x.paymentsCreditedAtCurrentValue)) := by
 cases t:x.laterAuthorizedDueDate? <;>simp [payment148,byDate,normallyDue,enoughPaid,t,ExclusionLaw.sameAnswer v] <;>grind
structure ShortSeries where
 elected : Bool
 monthsOfRedemptions : Nat
 extendedPeriodAuthorized : Nat
 maximumMaturityDays : Nat
 anyPrivate : Bool
 deriving Repr,FromJson,ToJson
def aggregateSeries (x : ShortSeries) :=
 x.elected && x.monthsOfRedemptions≤max 6 x.extendedPeriodAuthorized && x.maximumMaturityDays≤270 && !x.anyPrivate
theorem no_long_series (x : ShortSeries) (v : Bool) :
 some (aggregateSeries x)=some v ↔ (¬v ↔
 ¬x.elected ∨ x.anyPrivate ∨ x.maximumMaturityDays>270 ∨
 (x.monthsOfRedemptions>6 ∧ x.monthsOfRedemptions>x.extendedPeriodAuthorized)) := by
 simp [aggregateSeries,ExclusionLaw.sameAnswer v];grind
structure Spending where
 proceeds : Nat
 grossLessExcludedAmounts : Nat
 spentAfterSubtractingPrincipalBySixMonths : Nat
 spentAfterSubtractingPrincipalByOneYear : Nat
 rebatePaidOnRemainingNonexceptedAmounts : Bool
 allPublicOrCharityAndNoAnticipation : Bool
 deriving Repr,FromJson,ToJson
def earlyUse (x : Spending) :=
 let left:=x.grossLessExcludedAmounts-x.spentAfterSubtractingPrincipalBySixMonths
 x.rebatePaidOnRemainingNonexceptedAmounts && (left==0 ||
 (x.allPublicOrCharityAndNoAnticipation && 20*left≤x.proceeds &&
  x.spentAfterSubtractingPrincipalByOneYear≥x.grossLessExcludedAmounts))
theorem six_or_twelve (x : Spending) (v : Bool) :
 some (earlyUse x)=some v ↔ (v ↔ x.rebatePaidOnRemainingNonexceptedAmounts ∧
 (x.grossLessExcludedAmounts≤x.spentAfterSubtractingPrincipalBySixMonths ∨
 (x.allPublicOrCharityAndNoAnticipation ∧ x.spentAfterSubtractingPrincipalByOneYear≥x.grossLessExcludedAmounts ∧
  x.grossLessExcludedAmounts≤x.spentAfterSubtractingPrincipalBySixMonths+x.proceeds/20))) := by
 simp [earlyUse,ExclusionLaw.sameAnswer v];grind
-- Daily cumulative amounts (including the issuance day)
-- tested starting the next day. Distinguish a short record
-- with no observed crossing from a complete negative finding.
structure Anticipated where
 issued : California.Date
 amount : Nat
 expensesAndOtherAvailable : List (Nat × Nat)
 deriving Repr,FromJson,ToJson
def sixMonths (x : Anticipated) :=
 Home.ordinal (ISO.afterMonths x.issued 6)-Home.ordinal x.issued
def observed (x : Anticipated) := x.expensesAndOtherAvailable.take (sixMonths x)
def deficit (a : Nat) (p : Nat × Nat) := decide (10*(p.1-p.2)>9*a)
def deficitDay (x : Anticipated) : Option Nat :=
 if !x.issued.valid then none else
 match (observed x).findIdx? (deficit x.amount) with
 | some j=>some (j+1)
 | none=>if (observed x).length=sixMonths x then some 0 else none
theorem timing_of_deficit (x : Anticipated) (v : Nat) :
 deficitDay x=some v ↔ x.issued.valid ∧
 ((v=0 ∧ (observed x).length=sixMonths x ∧ ∀ p∈observed x, ¬deficit x.amount p) ∨
  ∃ j,(observed x).findIdx? (deficit x.amount)=some j ∧ v=j+1) := by
 have h:=List.findIdx?_eq_none_iff (xs:=observed x) (p:=deficit x.amount)
 unfold deficitDay
 cases k:(observed x).findIdx? (deficit x.amount) <;>simp <;> grind
theorem earliest_deficit (x : Anticipated) (j : Nat)
 (h:deficitDay x=some (j+1)) :
 ∃ inside:j<(observed x).length, deficit x.amount ((observed x)[j]) ∧
 ∀ k (earlier:k<j), deficit x.amount ((observed x)[k]'(Nat.lt_trans earlier inside))=false := by
 rcases ((timing_of_deficit _ _).mp h).2 with ⟨bad,_⟩|⟨i,t,e⟩
 · omega
 have eq:j=i:=by omega
 subst i
 obtain ⟨a,b⟩:=List.findIdx?_eq_some_iff_findIdx_eq.mp t
 exact ⟨a,(List.findIdx_eq a).mp b⟩

def interimPayment (final : Bool) : Installment :=
 ⟨⟨2020,5,9⟩,⟨2020,5,9⟩,⟨2025,5,9⟩,final,false,none,4100,3690,⟨2025,7,8⟩⟩
end TaxLaw.BondLaw
