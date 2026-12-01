import TaxLaw.FiduciaryTaxExceptions
import TaxLaw.CheckAlternatives

namespace TaxLaw.CheckTrustDeductions
open Lean FiduciaryLaw IncomeDeductionsLaw StatutoryCheck

/-- The additional reserve is one income lot. Only a trust loses the
    portion attributed to unrelated income that exceeds §512(b)(11). -/
def Limits (q : TaxableCharity) (v : LimitedGift) : Prop :=
  q.allowed512b11FromPayments ≤ q.eligiblePaid ∧
  unrelatedPortion q = some v.allocated ∧
  v.withheld + min v.allocated q.allowed512b11FromPayments = v.allocated ∧
  v.withheld + v.permitted = q.eligiblePaid + q.eligibleReserved

def permitted (ca : Bool) (f : FiduciaryGiving) (n : Nat) : Prop :=
  let r := f.additionalReserve
  let q := f.beforeAdditionalReserve
  (f.barredDueTo508dOr4948c4 ∧ n = 0) ∨
  (¬f.barredDueTo508dOr4948c4 ∧ ∃ extra,
    (r.authority.ordered ∧ (ReserveAllowed ca r → extra = r.grossSoReserved) ∧
     (¬ReserveAllowed ca r → extra = 0)) ∧
    match r.authority with
    | .estate => n = q.eligiblePaid + q.eligibleReserved + extra
    | _ => ∃ v, Limits {q with eligibleReserved := q.eligibleReserved+extra} v ∧ n = v.permitted)

theorem both_limits (ca : Bool) (f : FiduciaryGiving) (n : Nat) :
    giftsInState ca f = some n ↔ permitted ca f n := by
  have limit (x : TaxableCharity) (v) : Limits x v ↔ giftLimit x = some v :=
    (no_excess_over_actual_payment x v).symm
  simp only [permitted,limit,← two_distinct_cutoffs,giftsInState]
  cases b : f.barredDueTo508dOr4948c4
  · cases t : f.additionalReserve.authority <;>
      simp [potential642,Option.bind_eq_some_iff,Nat.add_assoc,eq_comm (a:=n)]
  · simp [eq_comm (a:=n)]

def verifyTerms : Outcome Nat := .needs "Reconcile dates, amounts and the unrelated-business allocation."

def deduction (ca : Bool) (q : FiduciaryGiving) :=
  liftAnswer (giftsInState ca q) .ordinary verifyTerms

theorem charity_agrees (ca : Bool) (q : FiduciaryGiving) (v) :
    deduction ca q = v ↔ liftLaw (permitted ca q) .ordinary verifyTerms v :=
  lift_agrees _ _ _ _ v (both_limits ca q)

def charitable (ca : Bool) : Rule :=
  rule _ (deduction ca) (charity_agrees ca) (datedReserve 30)

/-- Former §682(a) makes the recipient a beneficiary only for the income
    stream shifted by the decree. Child support has priority. -/
def Spouse (s : TrustSupport) (v : Income682) : Prop :=
  validSupportDates s ∧ (v.priorVersionGoverns ↔ Governs682 true s) ∧
  (v.priorVersionGoverns → v.remainsWithOtherSpouse = min s.eligibleStream s.fixedForMinorChildren) ∧
  (¬v.priorVersionGoverns → v.recipientAsBeneficiary = 0) ∧
  v.recipientAsBeneficiary + v.remainsWithOtherSpouse = s.eligibleStream

def beneficiary (v : Income682) : Outcome Income682 :=
  if v.priorVersionGoverns then .ordinary v else .outside

def checkDates : Outcome Income682 := .needs "Check execution, modification and payment dates."

def marriage (s : TrustSupport) :=
  inYear s.day.year (liftAnswer (underFormer682 true s) beneficiary checkDates)

theorem spouse_agrees (s : TrustSupport) (v) :
    marriage s = v ↔ thisYear s.day.year (liftLaw (Spouse s) beneficiary checkDates) v :=
  year_agrees _ _ _ v (lift_agrees _ _ _ _ v (priority_for_support true s))

def separation := rule _ marriage spouse_agrees (trustDecree 2019)

end TaxLaw.CheckTrustDeductions
