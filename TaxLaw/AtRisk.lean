import TaxLaw.LossLimits

namespace TaxLaw.Passive
open Lean

/-! §465, Form 6198. All financing principal in the computation is
    the taxpayer's share, §752 for partnerships where applicable.
    Lender relationship and the collateral valuation are facts. -/
structure Lender where
  governmentOrGovernmentGuaranteed : Bool
  activeRegularLending : Bool
  relatedBorrower : Bool
  commerciallyReasonableSameTerms : Bool
  sellerOrRelated : Bool
  promotionFeeOrRelated : Bool
  deriving Repr, ToJson, FromJson

def independent (allowCommercial : Bool) (p : Lender) :=
  p.activeRegularLending && (!p.relatedBorrower || (allowCommercial && p.commerciallyReasonableSameTerms)) &&
    !p.sellerOrRelated && !p.promotionFeeOrRelated

structure Borrowing where
  amountForActivity : Nat
  /-- Exclude mineral property. Incidental services and personal
      property for living accommodations don't disqualify. -/
  holdingRealProperty : Bool
  securedByUsedRealty : Bool
  nonrecourseOrRegulatoryException : Bool
  convertible : Bool
  lender : Lender
  personalLiability : Nat
  pledgedOutsideNetValueNotAlreadyCounted : Nat
  outsidePropertyFinancedUsingInsideCollateral : Bool
  prohibitedInterestLenderAfterExceptions : Bool
  protectedAgainstLoss : Nat
  deriving Repr, ToJson, FromJson

def nonrecourse (p : Borrowing) :=
  p.holdingRealProperty && p.securedByUsedRealty &&
    p.nonrecourseOrRegulatoryException && !p.convertible &&
    (p.lender.governmentOrGovernmentGuaranteed || independent true p.lender)

def adverseLender (ruleApplies interestedOrRelatedBeyondLendingOrCorpOwnership exceptionByReg : Bool) :=
  ruleApplies && interestedOrRelatedBeyondLendingOrCorpOwnership && !exceptionByReg

def collateral (p : Borrowing) :=
  if p.outsidePropertyFinancedUsingInsideCollateral then 0 else p.pledgedOutsideNetValueNotAlreadyCounted

/-- Protected principal is already allocated to the otherwise
    admitted recourse/collateral tranche. §465(b)(6) overrides (b). -/
def borrowed (p : Borrowing) :=
  if nonrecourse p then p.amountForActivity
  else if p.prohibitedInterestLenderAfterExceptions then 0
  else min p.amountForActivity (p.personalLiability + collateral p) - p.protectedAgainstLoss

theorem principal_once (p : Borrowing) :
    borrowed p ≤ p.amountForActivity ∧
    (nonrecourse p = true → borrowed p = p.amountForActivity) ∧
    (nonrecourse p = false → p.outsidePropertyFinancedUsingInsideCollateral = true →
      borrowed p ≤ p.personalLiability) := by
  simp [borrowed,collateral]; grind

theorem same_terms_not_enough (l : Lender)
    (related : l.relatedBorrower = true) :
    independent false l = false ∧
    (independent true l = true → l.commerciallyReasonableSameTerms = true ∧
      l.sellerOrRelated = false ∧ l.promotionFeeOrRelated = false) := by simp [independent,related]; grind

def group465 (commonTrade selfManaged partnershipOrS : Bool) (managedLossBps : Nat)
    (specialGroupingByReg : Option Bool) :=
  specialGroupingByReg.getD
    (commonTrade && (selfManaged || (partnershipOrS && managedLossBps ≥ 6500)))

def sameLeaseGroup (samePartnershipOrS leases1245 : Bool) (a b : Nat) :=
  samePartnershipOrS && leases1245 && a == b

/-- One net ordinary activity, after all deductions outside these
    three tests. 'basisRoom' is measured after current income,
    distributions and other basis adjustments. Historical passive
    losses have already passed basis and at-risk tests. -/
structure OwnerYear where
  currentNet : Int
  basisRoom : Option Nat
  basisHeld : Nat
  riskHeld : Nat
  moneyAndAdjustedPropertyNetAtStart : Int
  otherRiskIncrease : Nat
  removedOrShielded : Nat
  newFunds : List Borrowing
  riskTestApplies : Bool
  relevantPriorRiskReduction : Nat
  previousRecapture : Nat
  negativeFloor1978 : Nat
  deriving Repr, ToJson, FromJson

def basisLoss (x : OwnerYear) := x.basisHeld + (-x.currentNet).toNat

def fromBasis (x : OwnerYear) := min (basisLoss x) (x.basisRoom.getD (basisLoss x))

def untested (x : OwnerYear) : Int :=
  (x.currentNet.toNat:Int)-fromBasis x-x.riskHeld

def fund (x : OwnerYear) : Int :=
  x.moneyAndAdjustedPropertyNetAtStart + x.otherRiskIncrease + (x.newFunds.map borrowed).sum -
    x.removedOrShielded

def recaptured (pre1979 : Nat) (closing : Int) (reduced everIncluded : Nat) :=
  min (-closing-pre1979).toNat (reduced-everIncluded)

structure Limited where
  afterBasis : Int
  basisSuspended : Nat
  riskBefore : Int
  afterRisk : Int
  riskSuspended : Nat
  riskEndBeforeRecapture : Int
  includeNowAndDeductNext : Nat
  deriving DecidableEq, Repr, ToJson

def limit (x : OwnerYear) : Limited :=
  let before := untested x
  let rawLoss := (-before).toNat
  let room := fund x
  let use := if x.riskTestApplies then min rawLoss room.toNat else rawLoss
  let net := (before.toNat:Int)-use
  let closing := room+net
  let reversal := if x.riskTestApplies then
    recaptured x.negativeFloor1978 closing x.relevantPriorRiskReduction x.previousRecapture else 0
  ⟨before+x.riskHeld,basisLoss x-fromBasis x,room,net,rawLoss-use,closing,reversal⟩

theorem risk_reconciliation (x : OwnerYear) :
    let a := limit x
    a.afterRisk-x.currentNet+x.riskHeld+x.basisHeld = (a.basisSuspended:Int)+a.riskSuspended ∧
    (x.riskTestApplies = true → (-a.afterRisk).toNat ≤ a.riskBefore.toNat) := by
  cases h : x.riskTestApplies <;>
    simp [limit,h,untested,fromBasis,basisLoss] <;> omega

theorem separate_recapture (x : OwnerYear) :
    (limit x).includeNowAndDeductNext ≤ x.relevantPriorRiskReduction-x.previousRecapture ∧
      (limit {x with previousRecapture := 0}).afterRisk = (limit x).afterRisk := by
  constructor
  · simp only [limit,recaptured]; split <;> omega
  · rfl

def normal (n : Int) : OwnerYear :=
  ⟨n,none,0,0,1000000,0,0,[],true,0,0,0⟩

end TaxLaw.Passive
