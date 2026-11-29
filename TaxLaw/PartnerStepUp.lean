import TaxLaw.PartnerExit

namespace TaxLaw.FirmPartner
open Lean SourceReading

structure Fund where
  effectiveIrrevocableElection : Bool
  fundButForAct3c1or7 : Bool
  neverInBusiness : Bool
  substantiallyAllInvestment : Bool
  cashBP : Nat
  noBuiltInLossContributions : Bool
  allPrivateBeforeMonth24 : Bool
  actualRedemptionRestrictions : Bool
  termMonths : Nat
  deriving Repr, FromJson, ToJson

def alternative (f : Fund) :=
  f.effectiveIrrevocableElection && f.fundButForAct3c1or7 && f.neverInBusiness &&
  f.substantiallyAllInvestment && f.cashBP ≥ 9500 && f.noBuiltInLossContributions &&
  f.allPrivateBeforeMonth24 && f.actualRedemptionRestrictions && f.termMonths ≤ 180

structure Purchase where
  saleExchangeOrDeath : Bool
  election : Bool
  securitizationFund : Bool
  investmentElection : Option Fund
  insideAssetCost : Nat
  insideMarketValue : Nat
  hypotheticalAllocatedLoss : Nat
  transfereeInterestCost : Nat
  shareOfInsideCost : Nat
  priorUnrecoveredTransferLoss : Nat
  distributionReduction732 : Nat
  subsequentAssetLoss : Nat
  deriving Repr, FromJson, ToJson

def substantial (x : Purchase) := !x.securitizationFund && !x.investmentElection.any alternative &&
  (x.insideAssetCost > x.insideMarketValue+250000 || x.hypotheticalAllocatedLoss > 250000)

structure SpecialAdjustment where
  severe : Bool
  required : Bool
  transfereeOnly : Int
  transfereeBasisNotReduced : Nat
  afterSpecialDisallowance : Nat
  deriving Repr, ToJson, DecidableEq

def special (x : Purchase) :=
  let applies := x.saleExchangeOrDeath && (x.election || substantial x)
  let loss := if x.saleExchangeOrDeath && x.investmentElection.any alternative
    then min x.subsequentAssetLoss (x.priorUnrecoveredTransferLoss-x.distributionReduction732) else 0
  SpecialAdjustment.mk (substantial x) applies
    (if applies then (x.transfereeInterestCost:Int)-x.shareOfInsideCost else 0)
    loss (x.subsequentAssetLoss-loss)

def acquiredAdjustment : Article "US:743" := ⟨direct Purchase.saleExchangeOrDeath special⟩

theorem separate_tests (x : Purchase) (ok : x.saleExchangeOrDeath) (s : !x.securitizationFund)
    (p : x.investmentElection = none) (t : x.hypotheticalAllocatedLoss > 250000) :
    (special x).required = true := by simp_all [special,substantial]

def checkStep (x : Purchase) : Except String SpecialAdjustment := do
  if !x.saleExchangeOrDeath || x.shareOfInsideCost > x.insideAssetCost ||
     (x.investmentElection.any (fun f => f.cashBP > 10000 || f.termMonths == 0 ||
          x.securitizationFund || (alternative f && x.election))) then
    throw "Verify effective election, its continuing effect, authorized revocation and applicable loss rules"
  return special x

def sameNet (one : Nat) (fund := false) : Purchase :=
  let f := Fund.mk true true true true 9500 true true true 180
  ⟨true,false,false,if fund then some f else none,1000000,1100000,250000+one,
    350000-one,600000,80000,15000,92000⟩

/-- Negative common adjustment allocated under §755. Inputs
    are the otherwise allocable protected stock decrease and
    the agreed available basis of eligible nonstock property
    AFTER the like-category ordinary reduction. -/
structure Decrease where
  inCategory : Nat
  categoryCapacityExcludingPartnerStock : Nat
  otherwiseToRelatedStock : Nat
  otherPropertyAvailableAfterReduction : Nat

def reduce (x : Decrease) :=
  let current := min x.inCategory x.categoryCapacityExcludingPartnerStock
  let next := x.inCategory-current
  let stock := x.otherwiseToRelatedStock
  let other := min stock x.otherPropertyAvailableAfterReduction
  (current+other, next, stock-other)
def protect : Article "US:755" := ⟨direct (fun _ => true) reduce⟩

theorem negative_adjustment (x : Decrease) :
    let q := reduce x
    q.1+q.2.1+q.2.2 = x.inCategory+x.otherwiseToRelatedStock ∧
      (q.2.2 > 0 ↔ x.otherwiseToRelatedStock > x.otherPropertyAvailableAfterReduction) := by
  simp only [reduce]; omega

structure LikeKind where
  tested : Mixing
  costInOriginalContribution : Nat
  originalShareCost : Nat
  traditionalPropertyWithoutOffsetsConfirmed : Bool
  deriving Repr, ToJson, FromJson

structure Taken where
  replaceTimely : Bool
  contributedRecently : Bool
  gainToContributor : Int
  contributorCost : Nat
  firmBasisBeforeDistribution : Nat
  deriving DecidableEq, Repr, ToJson

def cross (x : LikeKind) : Except String Taken := do
  let q := x.tested
  let g := precontribution q
  if !x.traditionalPropertyWithoutOffsetsConfirmed ||
     !q.transfer.valid || !(ISO.afterMonths q.transfer 84).valid || !q.distributed.valid2025 ||
     q.distributed.stamp < q.transfer.stamp || !q.dueWithExtension.valid ||
     q.qualifiedReplacement.any (fun d => !d.valid || d.stamp < q.distributed.stamp) ||
     q.qualifyingExemptAmount > q.gainLossAssignedAtFairValue.natAbs ||
     (-g).toNat > min x.costInOriginalContribution x.originalShareCost then
    throw "Review transaction timing, method, exceptions and capital accounts"
  return ⟨replaceable q,before q.distributed q.transfer 7,g,
    (g+x.originalShareCost).toNat, (g+x.costInOriginalContribution).toNat⟩

def replaceExample (days : Nat) :=
  let d : California.Date := ⟨2025,3,28⟩
  LikeKind.mk ⟨⟨2019,3,28⟩,d,false,200000,some (California.Statute.plusDays days d),
    ⟨2026,4,15⟩,150000⟩ 100000 100000 true

theorem one_more :
    precontribution (replaceExample 180).tested = 50000 ∧
      precontribution (replaceExample 181).tested = 200000 := by decide +kernel

end TaxLaw.FirmPartner
