import TaxLaw.AcquirerAndTransferorYear

namespace TaxLaw.CorporateEarningsLaw
open Lean

-- Preserve separate positive and deficit accounts from each earlier
-- acquisition. Reg. §1.381(c)(2)-1(a)(5) and (b).
structure EarningsBuckets where
  positive : Nat
  deficit : Nat
  deriving Repr, ToJson, FromJson, DecidableEq

def successorProfits (p : EarningsBuckets) (change : Int) : EarningsBuckets :=
  ⟨p.positive+(change.toNat-p.deficit)-(-change).toNat,
   p.deficit-change.toNat+((-change).toNat-p.positive)⟩
def joinedProfits (x y : EarningsBuckets) : EarningsBuckets :=
  ⟨x.positive+y.positive,x.deficit+y.deficit⟩
def multiplyProfits (x : EarningsBuckets) (days : Nat) : EarningsBuckets :=
  ⟨x.positive*days,x.deficit*days⟩

theorem separate_accounts_reconcile (p : EarningsBuckets) (change : Int) :
    let r := successorProfits p change
    (r.positive : Int)-r.deficit = (p.positive : Int)-p.deficit+change ∧
      (0 ≤ change → p.positive ≤ r.positive) ∧
      (change ≤ 0 → p.deficit ≤ r.deficit) := by
  simp only [successorProfits]
  omega

structure SuccessionEarnings where
  acquirerOpening : EarningsBuckets
  transferorAtClose : EarningsBuckets
  undistributedOperatingChange : Int
  -- Reg. §1.381(c)(2)-1(a)(6)(ii) permits actual allocation of an
  -- operating deficit. Otherwise use the ratable part of the year.
  actualThroughCloseIfOperatingDeficit : Option Int := none
  deriving Repr, ToJson, FromJson
def earningsThroughEnd (x : SuccessionEarnings) (total after : Nat) : EarningsBuckets :=
  let actual := x.actualThroughCloseIfOperatingDeficit
  let split := x.undistributedOperatingChange < 0 && after > 0 && after < total
  let early := if split && actual.isSome then actual.getD 0 * total
    else x.undistributedOperatingChange * (total-after : Nat)
  let late := x.undistributedOperatingChange * total - early
  let old := successorProfits (multiplyProfits x.acquirerOpening total) early
  successorProfits (joinedProfits old (multiplyProfits x.transferorAtClose total)) late

def twoIssuerAccounts : SuccessionEarnings :=
  ⟨⟨100000,0⟩,⟨0,200000⟩,365000,none⟩
theorem deficit_waits_on_profits :
    earningsThroughEnd twoIssuerAccounts 365 184 = ⟨281000*365,16000*365⟩ ∧
    earningsThroughEnd twoIssuerAccounts 365 0 = ⟨465000*365,200000*365⟩ ∧
    successorProfits ⟨281000,16000⟩ 16001 = ⟨281001,0⟩ ∧
    successorProfits ⟨281000,16000⟩ (-50) = ⟨280950,16000⟩ :=
  by decide +kernel

structure LaterClaim where
  amount : Nat
  assumedBeforeLiabilityArose : Bool
  predecessorCouldDeduct : Bool
  reflectedInPrice : Bool
  paidOrAccrued : Bool
  deriving Repr, ToJson, FromJson
def deductibleLater (x : LaterClaim) :=
  x.assumedBeforeLiabilityArose && x.predecessorCouldDeduct && x.paidOrAccrued && !x.reflectedInPrice
theorem reflected_claim_once (x : LaterClaim) (priced : x.reflectedInPrice) :
    deductibleLater x = false := by simp [deductibleLater,priced]

structure CarryFacts where
  closing : SuccessionFacts
  year : EnterpriseLaw.MeasuringYear
  taxableExcludingNOL : Nat
  modifiedSection172bIncome : Nat
  netCapitalBeforeCarry : Nat
  operatingCarry : Nat
  capitalCarry : Nat
  interestCarry : Nat
  earnings : SuccessionEarnings
  differentAccounting : Bool := false
  differentInventory : Bool := false
  oldAndNewDepreciableBasis : List (Nat × Nat) := []
  laterClaims : List LaterClaim := []
  -- Excess available under §170(b)(2), ordered by predecessor
  -- taxable year, beginning with the year ending on the transfer.
  excessContributionsLatestFirst : List Nat := []
  deficiencyDividend547 : Nat := 0
  deficiencyDividend860 : Nat := 0
  deriving Repr, ToJson, FromJson
def eligibleCarryYear (x : CarryFacts) :=
  (inherits381 x.closing).join.isSome && EnterpriseLaw.annualPeriod x.year &&
    (actual381 x.closing).stamp ≤ x.year.ends.stamp
def inheritedInterest (x : CarryFacts) (state : Bool) :=
  if !state && eligibleCarryYear x &&
      subsequentDays x.closing x.year > 0 then x.interestCarry else 0
def contributionCarry (x : CarryFacts) :=
  if eligibleCarryYear x &&
    x.year.begins.stamp > (actual381 x.closing).stamp then (x.excessContributionsLatestFirst.take 5).sum
  else 0
def businessTransferred : CarryFacts :=
  {closing := closingC 0, year := EnterpriseLaw.calendar25,
   taxableExcludingNOL := 365000, modifiedSection172bIncome := 401500, netCapitalBeforeCarry := 36500,
   operatingCarry := 300000, capitalCarry := 60000, interestCarry := 30000, earnings := twoIssuerAccounts,
   oldAndNewDepreciableBasis := [(59000,64000),(21000,16000)],
   laterClaims := [⟨1500,true,true,true,true⟩,⟨800,true,true,false,true⟩],
   excessContributionsLatestFirst := [3100,1800,0,0,100,500]}
theorem ends_after_differs_from_begins_after :
    inheritedInterest businessTransferred false = 30000 ∧
    inheritedInterest businessTransferred true = 0 ∧
    contributionCarry businessTransferred = 0 ∧
    contributionCarry {businessTransferred with
      year := ⟨⟨2026,1,1⟩,⟨2026,12,31⟩⟩} = 5000 := by decide +kernel
end TaxLaw.CorporateEarningsLaw
