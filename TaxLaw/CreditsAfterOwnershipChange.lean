import TaxLaw.CorporationOwnershipLimit

namespace TaxLaw.CorporateEarningsLaw
open Lean

-- Enter otherwise currently allowable post-change amounts. Apply
-- the same change-year allocation method to losses and credits.
structure PriorityLosses where
  recognizedCapital : Nat := 0
  priorCapital : Nat := 0
  recognizedOther : Nat := 0
  interest : Nat := 0
  remainingLoss : Nat := 0
  deriving Repr, ToJson, FromJson, DecidableEq
def capitalPriority (x : PriorityLosses) := x.recognizedCapital+x.priorCapital
def otherPriority (x : PriorityLosses) := x.recognizedOther+x.interest+x.remainingLoss

def usePrechangeLosses (x : PriorityLosses) (room capital : Nat) (ca : Bool) : PriorityLosses :=
  let first := min x.recognizedCapital (min room capital)
  let second := min x.priorCapital (min room capital-first)
  let third := min x.recognizedOther (room-first-second)
  let fourth := if ca then 0 else min x.interest (room-first-second-third)
  let fifth := min x.remainingLoss (room-first-second-third-fourth)
  ⟨first,second,third,fourth,fifth⟩
theorem losses_fit_and_preserve_order (x : PriorityLosses) (room capital : Nat) (ca : Bool) :
    let r := usePrechangeLosses x room capital ca
    capitalPriority r ≤ capital ∧ capitalPriority r+otherPriority r ≤ room ∧
      (r.priorCapital > 0 → r.recognizedCapital = x.recognizedCapital) ∧
      (ca → r.interest = 0) := by
  cases ca <;> simp only [usePrechangeLosses,capitalPriority,otherPriority,
    Bool.false_eq_true,false_implies,true_implies,and_true,↓reduceIte] <;> omega

structure CreditDemands where
  foreign : Nat := 0
  business : Nat := 0
  minimum : Nat := 0
  deriving Repr, ToJson, FromJson, DecidableEq
def creditTotal (c : CreditDemands) := c.foreign+c.business+c.minimum

-- Keep tax amounts in units of $1/10000; retain the exact
-- income equivalent of absorbed credits under Reg. §1.383-1(e).
def priorityCredits (x : CreditDemands) (room : Nat) (ca : Bool) : CreditDemands :=
  let first := if ca then 0 else min room (x.foreign*10000)
  let second := min (room-first) (x.business*10000)
  let third := min (room-first-second) (x.minimum*10000)
  ⟨first,second,third⟩
def taxCapacity383 (taxable remaining rate floor : Nat) :=
  max (taxable*rate) (floor*10000) - max ((taxable-remaining)*rate) (floor*10000)
theorem each_credit_uses_its_own_room (c : CreditDemands) (room : Nat) (state : Bool) :
    let used := priorityCredits c room state
    creditTotal used ≤ room ∧
      (used.minimum > 0 → used.business = c.business*10000) ∧
      (!state → used.business > 0 → used.foreign = c.foreign*10000) := by
  cases state <;> simp only [priorityCredits,creditTotal,Bool.false_eq_true,↓reduceIte,
      Bool.not_false,Bool.not_true,false_implies,true_implies,and_true] <;> omega
theorem capacity_cannot_create_income (n r rate floor : Nat) :
    taxCapacity383 n r rate floor ≤ r*rate := by
  have h : n*rate ≤ (n-r)*rate+r*rate := by
    rw [←Nat.add_mul]
    exact Nat.mul_le_mul_right rate (by omega)
  unfold taxCapacity383
  omega

structure CreditCase383 where
  change : LossLimitFacts
  taxableBeforeRestrictedDeductions : Nat
  eligibleCapitalGain : Nat
  losses : PriorityLosses
  credits : CreditDemands
  financial : Bool := false
  californiaMinimum : Nat := 0
  regularFlatRatePostChangeAmountsAndIndependentLimitsConfirmed : Bool
  deriving Repr, ToJson, FromJson

structure SpentCapacity where
  limitation : Nat
  deductions : PriorityLosses
  taxableAfterLosses : Nat
  remainingBeforeCredits : Nat
  creditCeilingUnits : Nat
  allowedCreditUnits : CreditDemands
  limitationCarryNumerator : Nat
  rateBasisPoints : Nat
  deriving Repr, ToJson, DecidableEq

def annualCreditUse (x : CreditCase383) (ca : Bool) : Option (Option SpentCapacity) := do
  let l := x.losses
  let q := x.change
  guard (x.regularFlatRatePostChangeAmountsAndIndependentLimitsConfirmed &&
    q.measured.begins.year == 2025 &&
    (q.excessCreditsOrCapital383 || l.priorCapital+creditTotal x.credits == 0) &&
    l.recognizedCapital+l.recognizedOther ≤ actualRBIL q &&
    (ca || l.interest ≤ q.disallowedInterest) &&
    l.remainingLoss ≤ q.priorOperatingLoss+(priorAllocation382 q).nolThroughDate)
  let active ← appliedRestriction q ca
  let some limit := active | return none
  let before := x.taxableBeforeRestrictedDeductions
  let used := usePrechangeLosses l (min limit before) x.eligibleCapitalGain ca
  let capital := capitalPriority used
  let ordinary := otherPriority used
  let remaining := limit-capital-ordinary
  let taxable := before-capital-ordinary
  let rate := if ca then (if x.financial then 1084 else 884) else 2100
  let floor := if ca then x.californiaMinimum else 0
  let room := taxCapacity383 taxable remaining rate floor
  let credits := priorityCredits x.credits room ca
  let carry := remaining*rate-creditTotal credits
  return some ⟨limit,used,taxable,remaining,room,credits,carry,rate⟩

def carryExample383 : CreditCase383 :=
  let x := {restrictedVintage 500001 with
    disallowedInterest := 10000,priorOperatingLoss := 14000,excessCreditsOrCapital383 := true}
  ⟨x,200000,25000,⟨0,24000,0,10000,14000⟩,⟨1245,2600,100⟩,false,800,true⟩
def creditsLeft383 (x : CreditCase383) (ca : Bool) :=
  (annualCreditUse x ca).join.map fun r =>
    (r.remainingBeforeCredits,r.creditCeilingUnits,
     r.allowedCreditUnits.foreign,r.allowedCreditUnits.business,r.allowedCreditUnits.minimum)
theorem foreign_first_state_excludes_interest :
    creditsLeft383 carryExample383 false = some (18424,38690400,12450000,26000000,240400) ∧
    creditsLeft383 carryExample383 true = some (28424,25126816,0,25126816,0) ∧
    taxCapacity383 8000 100000 884 800 = 0 :=
  by decide +kernel
theorem capital_before_operating :
    let c := usePrechangeLosses ⟨0,80000,0,0,100000⟩ 100000 60000 false
    capitalPriority c = 60000 ∧ otherPriority c = 40000 :=
  by decide +kernel
end TaxLaw.CorporateEarningsLaw
