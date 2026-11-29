import TaxLaw.DividedGift
namespace TaxLaw.Succession
open Lean SourceReading

inductive Relative where
  | spouse | descendantOfEitherOrSpouse | ancestorOfEitherOrSpouse
  | ownSiblingOrSpouse | none
  deriving DecidableEq, Repr, ToJson, FromJson
def closeFamily (x : Relative) := x == .spouse || x == .descendantOfEitherOrSpouse
def controlsBusiness (voteOrCapitalBP valueOrProfitBP : Nat) (generalPartnerLimited : Bool) :=
  generalPartnerLimited || max voteOrCapitalBP valueOrProfitBP ≥ 5000
structure Preferred where
  recipient : Relative
  transferorOrApplicableFamilyHoldsAfter : Bool
  listedTransferOrRetained : Bool
  sameClassOrProportionalWithoutLiabilityPower : Bool
  expandedControlBefore : Bool
  distributionRight : Bool
  qualifiedPayment : Bool
  liquidationPutCallOrConversion : Bool
  ordinaryDistributionValue : Nat
  lowestCombinedExerciseValue : Nat
  totalEquity : Nat
  relevantIndebtedness : Nat
  deriving Repr, ToJson, FromJson
def specialRetained (p : Preferred) :=
  closeFamily p.recipient && p.transferorOrApplicableFamilyHoldsAfter &&
   !p.listedTransferOrRetained && !p.sameClassOrProportionalWithoutLiabilityPower &&
    ((p.expandedControlBefore && p.distributionRight) || p.liquidationPutCallOrConversion)
def specialValue (p : Preferred) :=
  if p.distributionRight && p.qualifiedPayment then
    if p.liquidationPutCallOrConversion then p.lowestCombinedExerciseValue
    else p.ordinaryDistributionValue
  else 0
def juniorFloor (p : Preferred) := DRD.ratio 1 10 (p.totalEquity+p.relevantIndebtedness)
def senior : Article "US:2701" :=
  ⟨direct specialRetained (fun p => (specialValue p,juniorFloor p))⟩
theorem control_at_half : controlsBusiness 5000 0 false ∧ controlsBusiness 0 0 true ∧
    !controlsBusiness 4999 4999 false := by decide +kernel

inductive RetainedTrust where
  | qualifiedAnnualFixedOrPercent | noncontingentRemainderAllOthersQualified | other
  deriving DecidableEq, Repr, ToJson, FromJson
structure TrustInterest where
  recipient : Relative
  heldByOwnerOrApplicableFamily : Bool
  incomplete : Bool
  entireQualifiedResidenceOrRegulatoryExemption : Bool
  kept : RetainedTrust
  section7520Value : Nat
  valuePortion : Nat
  deriving Repr, ToJson, FromJson
def subjectTerm (t : TrustInterest) :=
  t.recipient != .none && t.heldByOwnerOrApplicableFamily && !t.incomplete &&
      !t.entireQualifiedResidenceOrRegulatoryExemption
def keptValue (t : TrustInterest) :=
  if t.kept == .other then 0 else t.section7520Value
def trustPartial : Article "US:2702" := ⟨direct subjectTerm keptValue⟩

structure Limitation where
  bargainUseAcquisitionOrRestraint : Bool
  genuineBusiness : Bool
  notFamilyUnderpricingDevice : Bool
  comparableDeal : Bool
def disregard (v : Limitation) :=
  v.bargainUseAcquisitionOrRestraint && !(v.genuineBusiness && v.notFamilyUnderpricingDevice && v.comparableDeal)
def buySell : Article "US:2703" :=
  ⟨direct (fun _ : Limitation × Nat × Nat => true)
     (fun (r,subjectToRestriction,without) => if disregard r then without else subjectToRestriction)⟩
theorem all_three (v : Limitation) (h : v.bargainUseAcquisitionOrRestraint) :
    disregard v = false ↔ v.genuineBusiness && v.notFamilyUnderpricingDevice && v.comparableDeal := by
  simp [disregard,h]

structure Restriction where
  familyControlsBefore : Bool
  familyControlsAfter : Bool
  votingLiquidationOrSimilarLapse : Bool
  fmvImmediatelyBeforeAsNonlapsing : Nat
  fmvImmediatelyAfter : Nat
  transferToFamily : Bool
  restrictsLiquidationBeyondDefaultLaw : Bool
  lapsesOrFamilyCanRemove : Bool
  commercialUnrelatedDebtOrRequiredByLaw : Bool
  deriving Repr, ToJson, FromJson
def lostRights (x : Restriction) :=
  if x.familyControlsBefore && x.familyControlsAfter && x.votingLiquidationOrSimilarLapse then
    x.fmvImmediatelyBeforeAsNonlapsing-x.fmvImmediatelyAfter else 0
def ignoreRestriction (x : Restriction) :=
  x.familyControlsBefore && x.transferToFamily && x.restrictsLiquidationBeyondDefaultLaw &&
   x.lapsesOrFamilyCanRemove && !x.commercialUnrelatedDebtOrRequiredByLaw
def lapses : Article "US:2704" :=
  ⟨direct (fun _ => true) (fun x => (lostRights x,ignoreRestriction x))⟩
theorem no_family_after (t : Restriction) (h : t.familyControlsAfter = false) :
    lostRights t = 0 ∧ ignoreRestriction {t with familyControlsAfter := true} = ignoreRestriction t := by
  simp [lostRights,ignoreRestriction,h]
end TaxLaw.Succession
