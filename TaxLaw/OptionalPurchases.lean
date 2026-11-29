import TaxLaw.OptionalParts
namespace TaxLaw.OptionalSales
open Lean
/-! Schedule A pp. 3, 6. One homogeneous charge per receipt ID,
    gross paid and same-year refunds in cents. Prior-year recoveries
    must be accounted for independently on the return. -/
inductive Project where | home | substantialAddition | majorRenovation | other
  deriving DecidableEq, FromJson, ToJson, Repr

inductive Built where
  | directLevy
  | ownerPurchasedAndPaidForMaterials
  | contractor (agentByStateLaw authorizedInName mustFollowDirections : Bool)
  | other
  deriving DecidableEq, FromJson, ToJson, Repr

def qualifying : Built → Bool
  | .contractor a n d => a && n && d
  | .other => false
  | _ => true

inductive Item where
  | vehicle (leased : Bool)
  | boat | aircraft | home (project : Project) (method : Built)
  | food | clothing | medicalSupplies | ordinary
  deriving DecidableEq,FromJson,ToJson,Repr

def specified : Item → Bool
  | .vehicle _ | .boat | .aircraft => true
  | .home p b => p != .other && qualifying b
  | _ => false

inductive Nature where
  | retail (broadSingleRateIgnoringStatutoryExceptions : Bool)
  | useOrStorageOrConsumption (complementsDeductibleGeneralSalesTax : Bool)
  | other
  deriving DecidableEq,FromJson,ToJson,Repr

def broad : Nature → Bool
  | .retail b | .useOrStorageOrConsumption b => b
  | .other => false

structure Charge where
  id : Nat
  paid : Date
  item : Item
  stateLocalTaxPaidByConsumer : Bool
  onBuyerOrSeparatelyStated : Bool
  business : Bool
  principalAndPersonalUseVerified : Bool
  nature : Nature
  generalPPM : Nat
  paidPPM : Nat
  retainedBaseCents : Nat
  paidCents : Nat
  sameYearRefundCents : Nat
  deriving Repr,ToJson,FromJson

def net (x : Charge) := x.paidCents-x.sameYearRefundCents
def general (x : Charge) := California.ppm x.retainedBaseCents x.generalPPM

def reconciled (x : Charge) :=
  x.principalAndPersonalUseVerified && x.paid.valid && x.sameYearRefundCents ≤ x.paidCents &&
  0 < x.generalPPM && x.generalPPM ≤ 1000000 && x.paidPPM ≤ 1000000 &&
  net x == California.ppm x.retainedBaseCents x.paidPPM

def eligible (x : Charge) :=
  x.paid.valid2025 && x.stateLocalTaxPaidByConsumer && x.onBuyerOrSeparatelyStated &&
  !x.business && broad x.nature

def actual (x : Charge) : Nat :=
  if !eligible x then 0 else
  match x.item with
  | .vehicle _ => min (net x) (general x)
  | .food | .clothing | .medicalSupplies => if x.paidPPM ≤ x.generalPPM then net x else 0
  | _ => if x.paidPPM = x.generalPPM then net x else 0

def supplement (x : Charge) := if specified x.item then actual x else 0

theorem bounded (x : Charge) : supplement x ≤ actual x ∧ actual x ≤ net x ∧ net x ≤ x.paidCents := by
  unfold supplement actual; split <;> (try split) <;> (try split) <;> (try split) <;>
    simp only [net] <;> omega

theorem agents (x : Charge) (p : Project) (a n d : Bool)
    (agent : x.item = .home p (.contractor a n d)) :
    0 < supplement x ↔ p ≠ .other ∧ a ∧ n ∧ d ∧ eligible x ∧
      x.generalPPM = x.paidPPM ∧ x.sameYearRefundCents < x.paidCents := by
  simp only [supplement,specified,agent,qualifying,actual,net,Bool.and_eq_true,bne_iff_ne]
  grind

theorem reduced (x : Charge) (paid : eligible x)
    (lower : x.paidPPM < x.generalPPM) :
    (x.item = .food ∨ x.item = .clothing ∨ x.item = .medicalSupplies →
      actual x = net x ∧ supplement x = 0) ∧
    (x.item = .boat ∨ x.item = .aircraft → actual x = 0 ∧ supplement x = 0) := by
  constructor
  · rintro (h | h | h) <;> simp [actual,supplement,specified,paid,h,Nat.le_of_lt lower]
  · rintro (h | h) <;> simp [actual,supplement,specified,paid,h,Nat.ne_of_lt lower]

theorem motor (x : Charge) (lease : Bool) (m : x.item = .vehicle lease) (pay : eligible x) :
    supplement x = min (net x) (general x) ∧ supplement x = actual x := by
  simp [supplement,specified,actual,pay,m]

theorem barred (x : Charge)
    (h : x.business ∨ x.paid.year ≠ 2025 ∨ !broad x.nature ∨ !x.onBuyerOrSeparatelyStated) :
    actual x = 0 ∧ supplement x = 0 := by
  have no : eligible x = false := by simp [eligible,California.Date.valid2025] at *; grind
  simp [actual,supplement,no]
end TaxLaw.OptionalSales
