import TaxLaw.UnifiedTransfer
namespace TaxLaw.Succession
open Lean SourceReading
open California (Date)

-- Dollar interests are mutually exclusive; amounts already subject
-- to one provision must not be added again under another.
def ownershipAtDeath : Article "US:2033" :=
  ⟨direct (fun q : Bool × Nat => q.1) (fun (_,interestAtDeath) => interestAtDeath)⟩
def statutorySpouse : Article "US:2034" :=
  ⟨direct (fun q : Bool × Bool × Nat => q.1 && q.2.1)
    (fun (_,_,dowerCurtesyOrSubstitute) => dowerCurtesyOrSubstitute)⟩
def enactment : Article "US:2045" :=
  ⟨direct (fun q : Nat × Option Bool => 2034 ≤ q.1 && q.1 ≤ 2042)
    (fun (_,specialTimingRuleSatisfied) => specialTimingRuleSatisfied.getD true)⟩
def moneyPaid (amount onlyRelinquishedMaritalRights : Nat) := amount-onlyRelinquishedMaritalRights
def subtractPrice (value payments : Nat) := value-payments
def consideration : Article "US:2043" :=
  ⟨direct (fun q : Nat × Nat × Nat × Nat => (2035 ≤ q.1 && q.1 ≤ 2038) || q.1 == 2041)
    (fun (_,fmv,v,e) => subtractPrice fmv (moneyPaid v e))⟩

structure Retention where
  date : Date
  fullAdequateBonaFideSale : Bool
  fmv : Nat
  qualifyingPrice : Nat
  lifeOrPeriodMeasuredByDeathOrNotEnded : Bool
  enjoymentIncomeOrPowerToDesignate : Bool
  retainedVote : Bool
  voteOrAttributedPeakLastThreeAfterTransferBP : Nat
  survivesOnly : Bool
  reversionOtherThanIncome : Nat
  otherGeneralPowerImmediatelyUsable : Bool
  alterRevokeAmendOrTerminate : Bool
  heldAtDeath : Bool
  releasedWithinThree : Bool
  deriving Repr, ToJson, FromJson
def modern (r : Retention) :=
  r.date.valid && 19871217 < r.date.stamp && r.date.year ≤ 2025 &&
     r.voteOrAttributedPeakLastThreeAfterTransferBP ≤ 10000 &&
     !(r.heldAtDeath && r.releasedWithinThree)
def retained (r : Retention) := r.lifeOrPeriodMeasuredByDeathOrNotEnded &&
  (r.enjoymentIncomeOrPowerToDesignate ||
    (r.retainedVote && r.voteOrAttributedPeakLastThreeAfterTransferBP ≥ 2000))
def reverts (r : Retention) :=
  r.survivesOnly && 20*r.reversionOtherThanIncome > r.fmv && !r.otherGeneralPowerImmediatelyUsable
def remaining (r : Retention) (acted : Bool) :=
  if !r.fullAdequateBonaFideSale && acted then subtractPrice r.fmv r.qualifyingPrice else 0
def lifeInterest : Article "US:2036" :=
  ⟨direct modern (fun r => remaining r (r.heldAtDeath && retained r))⟩
def contingent : Article "US:2037" :=
  ⟨direct modern (fun r => remaining r (r.heldAtDeath && reverts r))⟩
def changeable : Article "US:2038" :=
  ⟨direct modern (fun r => remaining r
    ((r.heldAtDeath || r.releasedWithinThree) && r.alterRevokeAmendOrTerminate))⟩
def assessRetained (r : Retention) :=
  remaining r ((r.heldAtDeath || r.releasedWithinThree) &&
    (retained r || reverts r || r.alterRevokeAmendOrTerminate))

structure BeforeDeath where
  withinThree : Bool
  codeIfPowerKept : Nat
  fullSale : Bool
  wouldEnterAfterConsideration : Nat
  ch12ActuallyPaidOnGiftByDecedentOrSpouse : Nat
  statutorySpecialPurposesValue : Nat
  specialPurposeLifePolicyOrReportableGift : Bool
def priorTransfer (r : BeforeDeath) :=
  let allowed := !r.fullSale && r.withinThree
  (if allowed && [2036,2037,2038,2042].contains r.codeIfPowerKept then r.wouldEnterAfterConsideration else 0,
   if r.withinThree then r.ch12ActuallyPaidOnGiftByDecedentOrSpouse else 0,
   if allowed && r.specialPurposeLifePolicyOrReportableGift then r.statutorySpecialPurposesValue else 0)
def bringBack : Article "US:2035" := ⟨direct (fun _ => true) priorTransfer⟩

theorem no_triple_charge (r : Retention) :
    assessRetained r ≤ r.fmv ∧ (r.fullAdequateBonaFideSale → assessRetained r = 0) := by
  unfold assessRetained remaining subtractPrice; grind
theorem income_not_reversion (r : Retention) (h : 20*r.reversionOtherThanIncome ≤ r.fmv) :
    reverts r = false := by simp [reverts,show ¬20*r.reversionOtherThanIncome > r.fmv by omega]
theorem no_automatic_grossup (r : BeforeDeath) (h : r.codeIfPowerKept = 2033) :
    (priorTransfer r).1 = 0 := by simp [priorTransfer,h]
end TaxLaw.Succession
