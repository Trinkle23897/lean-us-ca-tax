import TaxLaw.StatutoryCheck
import TaxLaw.InterestInstruments

namespace TaxLaw.CheckFederalGroundRents
open Lean StatutoryCheck

open California (Date)

structure Lease where
  assignableLandLeaseWithoutConsent : Bool
  yearsWithLesseeOptionRenewals : Nat
  additionalFractionOfYear : Bool
  statutoryLocalOrStateRightNowOrLater : Bool
  terminatesAndAcquiresEntireLessorInterest : Bool
  determinateOrDeterminablePrice : Bool
  primarilySecuresRent : Bool
  deriving Repr, ToJson, FromJson

def redeemable (x : Lease) :=
  let time := 2*x.yearsWithLesseeOptionRenewals + if x.additionalFractionOfYear then 1 else 0
  time > 30 && x.assignableLandLeaseWithoutConsent && x.primarilySecuresRent &&
    x.determinateOrDeterminablePrice && x.statutoryLocalOrStateRightNowOrLater &&
    x.terminatesAndAcquiresEntireLessorInterest

def statutoryLease (x : Lease) : Prop :=
  x.assignableLandLeaseWithoutConsent ∧
  (x.yearsWithLesseeOptionRenewals > 15 ∨
    (x.yearsWithLesseeOptionRenewals = 15 ∧ x.additionalFractionOfYear)) ∧
  x.terminatesAndAcquiresEntireLessorInterest ∧ x.statutoryLocalOrStateRightNowOrLater ∧
  x.determinateOrDeterminablePrice ∧ x.primarilySecuresRent

theorem exactly_fifteen_excluded (x : Lease) : redeemable x = true ↔ statutoryLease x := by
  simp [redeemable,statutoryLease]
  grind

structure Payment where
  lease : Lease
  annualOrPeriodic : Bool
  paidIncludingRedemptionCents : Nat
  redemptionCents : Nat
  deriving Repr, ToJson, FromJson

def interest (p : Payment) := Interest.groundRent (redeemable p.lease) p.annualOrPeriodic
  p.paidIncludingRedemptionCents p.redemptionCents

noncomputable def rental (p : Payment) : Nat := by
  classical
  exact if statutoryLease p.lease ∧ p.annualOrPeriodic then
    p.paidIncludingRedemptionCents - p.redemptionCents else 0

theorem excludes_principal (p : Payment) : interest p = rental p := by
  have h := exactly_fifteen_excluded p.lease
  unfold interest Interest.groundRent rental
  grind

-- Property basis includes the redemption price at acquisition, even
-- for a predecessor with substituted basis. Disposition uses that
-- transaction's price instead. The historical exception is personal
-- to the creator of the reserved interest, not the property owner.
inductive Issue where
  | rental (annualOrPeriodic : Bool) (paidAndRedeemed redeemed : Nat)
  | purchaseOrPredecessorCost (nonMortgageCost priceAtAcquisition : Nat)
  | disposal (otherProceeds priceOnTransfer : Nat)
  | retainedAtTransfer (reservedOrCreated : Date)
      (federalConsiderationThen : Option Nat) (basisAbsent1055 : Nat) (redemptionAtTransfer : Nat)
  deriving Repr, ToJson, FromJson

structure Facts where
  lease : Lease
  issue : Issue
  deriving Repr, ToJson, FromJson

inductive Effect where
  | mortgageInterest163c (cents : Nat)
  | propertyAcquisitionCost (cents : Nat)
  | amountRealized1001 (cents : Nat)
  | creatorBasis (cents : Nat)
  deriving Repr, DecidableEq, ToJson

def needDate := "核对保留或设定地租的日期"
def paymentError := "所付赎回本金超过本期合计付款"

def result (l : Lease) : Issue → Outcome Effect
  | .rental annual paid principal =>
    if paid < principal then .needs paymentError
    else .ordinary (.mortgageInterest163c (interest ⟨l,annual,paid,principal⟩))
  | .purchaseOrPredecessorCost cost price => .ordinary (.propertyAcquisitionCost (cost+price))
  | .disposal other price => .ordinary (.amountRealized1001 (other+price))
  | .retainedAtTransfer day thenAmount basis price =>
    if !day.valid then .needs needDate
    else if day.stamp < 19630411 then .special (.creatorBasis (thenAmount.getD basis))
    else .ordinary (.creatorBasis price)

def run (p : Facts) : Outcome Effect :=
  if redeemable p.lease then result p.lease p.issue else .outside

def entitled (l : Lease) (y : Outcome Effect) : Issue → Prop
  | .rental annual paid principal =>
    (principal > paid ∧ y = .needs paymentError) ∨
    (principal ≤ paid ∧ y = .ordinary (.mortgageInterest163c (rental ⟨l,annual,paid,principal⟩)))
  | .purchaseOrPredecessorCost cost price => y = .ordinary (.propertyAcquisitionCost (price+cost))
  | .disposal other price => y = .ordinary (.amountRealized1001 (price+other))
  | .retainedAtTransfer date included basis price =>
    (date.valid = false ∧ y = .needs needDate) ∨ (date.valid ∧
      ((19630410 < date.stamp ∧ y = .ordinary (.creatorBasis price)) ∨
       (date.stamp ≤ 19630410 ∧ ((included = none ∧ y = .special (.creatorBasis basis)) ∨
        ∃ n ∈ included, y = .special (.creatorBasis n)))))

def law (x : Facts) (y : Outcome Effect) :=
  (¬statutoryLease x.lease ∧ y = .outside) ∨ (statutoryLease x.lease ∧ entitled x.lease y x.issue)

theorem agrees (x : Facts) (y : Outcome Effect) : run x = y ↔ law x y := by
  have h := exactly_fifteen_excluded x.lease
  unfold law run
  cases he : x.issue <;> simp only [result,entitled,← excludes_principal]
  case retainedAtTransfer d a _ _ => cases a <;> simp <;> grind
  all_goals grind

def lease : Lease := ⟨true,15,true,true,true,true,true⟩
def old (n : Option Nat) : Facts :=
  ⟨lease,.retainedAtTransfer ⟨1963,4,10⟩ n 50000 200000⟩

theorem preserved_creator_and_current_owner :
    run (old none) = .special (.creatorBasis 50000) ∧
    run (old (some 170000)) = .special (.creatorBasis 170000) ∧
    run ⟨lease,.purchaseOrPredecessorCost 1000000 160000⟩ =
      .ordinary (.propertyAcquisitionCost 1160000) ∧
    run ⟨lease,.rental true 212000 200000⟩ = .ordinary (.mortgageInterest163c 12000) ∧
    run ⟨{lease with additionalFractionOfYear := false},.rental true 212000 200000⟩ =
      .outside ∧
    run ⟨{lease with statutoryLocalOrStateRightNowOrLater := false},.rental true 12000 0⟩ =
      .outside := by decide +kernel

def ground : Rule := rule law run agrees (old none)

end TaxLaw.CheckFederalGroundRents
