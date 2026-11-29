import TaxLaw.CouponDisposition
import TaxLaw.IssueDiscount
import TaxLaw.Procedure
namespace TaxLaw.Coupon
open Lean
open California (Date)

-- Fixed positive payment at maturity only, common regular periods,
-- no premium, irregular stub, mortgage, variable or contingent return.
structure Note where
  kind : Asset
  bought : Date
  due : Date
  periods : Nat
  monthsPerPeriod : Nat
  purchasedCents : Nat
  dueCents : Nat
  purchaseRate : Nat
  couponRate : Nat
  originalYieldElected : Option Nat
  periodRateDenominator : Nat
  directFromOrdinaryInventoryAlreadyStrippedJune10 : Bool
  establishedZeroWithValidPeriodsAndYields : Bool
  deriving Repr,FromJson,ToJson,DecidableEq

def selectedOriginal (q : Note) := q.originalYieldElected.getD q.couponRate
def rate (q : Note) := min (selectedOriginal q) q.purchaseRate
def present (q : Note) (r : Nat) :=
  Markets.scaled q.dueCents (q.periodRateDenominator^q.periods)
    ((q.periodRateDenominator+r)^q.periods)
def hypothetical (q : Note) := present q (rate q)
def day (q : Note) (i : Nat) := Procedure.months q.bought (i*q.monthsPerPeriod)
def total (q : Note) := q.dueCents-q.purchasedCents

def consistent (q : Note) :=
  q.bought.valid && q.due.valid && q.bought.stamp > 19861022 &&
    q.establishedZeroWithValidPeriodsAndYields &&
    q.periodRateDenominator > 0 && q.periods > 0 && q.periods ≤ 600 &&
    q.monthsPerPeriod > 0 && q.monthsPerPeriod ≤ 12 &&
    q.bought.day ≤ 28 && q.due == day q q.periods &&
    q.purchasedCents > 0 && q.purchasedCents == present q q.purchaseRate &&
    q.purchasedCents ≤ hypothetical q && hypothetical q ≤ q.dueCents

theorem lower_yield (q : Note) :
    rate q ≤ q.purchaseRate ∧ rate q ≤ selectedOriginal q ∧
    (rate q = selectedOriginal q ↔ selectedOriginal q ≤ q.purchaseRate) ∧
    (∀ r, q.originalYieldElected = some r → rate q = min r q.purchaseRate) := by
  unfold rate selectedOriginal; grind

def older (q : Note) :=
  q.bought.stamp ≤ 19870610 || q.directFromOrdinaryInventoryAlreadyStrippedJune10
def completeYears (q : Note) := q.monthsPerPeriod*q.periods/12
def tiny (q : Note) :=
  q.bought.stamp ≥ 19910808 && 400*total q < q.dueCents*completeYears q

structure Portions where
  exemptOID : Nat
  taxableOID : Nat
  -- No current taxable OID. Do not assume basis increase or
  -- exemption of gain on redemption for this third bucket.
  otherDiscount : Nat
  deemedExemptPrice : Option Nat
  deriving Repr,DecidableEq,ToJson

def exemptPart (q : Note) (exemptUnderlying : Bool) :=
  if exemptUnderlying then q.dueCents-hypothetical q else 0
def exception (q : Note) (exemptUnderlying : Bool) :=
  tiny q || (exemptUnderlying && older q)

def divide (q : Note) (underlying : Bool) : Portions :=
  let a := exemptPart q underlying
  let remainder := total q-a
  let taxable := if exception q underlying then 0 else remainder
  ⟨a,taxable,remainder-taxable,if underlying then some (hypothetical q) else none⟩

theorem no_lost_discount (q : Note) (us : Bool) (ok : consistent q) :
    let x := divide q us
    x.exemptOID+x.taxableOID+x.otherDiscount = total q ∧
    (x.taxableOID > 0 ↔ ¬exception q us ∧ exemptPart q us < total q) := by
  simp only [consistent,Bool.and_eq_true,decide_eq_true_eq] at ok
  unfold divide exemptPart total
  grind

theorem narrow_exceptions (q : Note) :
    (older q → (divide q true).taxableOID = 0) ∧
    (tiny q → (divide q true).exemptOID = q.dueCents-hypothetical q ∧
              (divide q true).taxableOID = 0 ∧ (divide q false).taxableOID = 0) ∧
    (400*total q = q.dueCents*completeYears q → tiny q = false) := by
  simp [divide,exemptPart,exception,tiny]; grind
end TaxLaw.Coupon
