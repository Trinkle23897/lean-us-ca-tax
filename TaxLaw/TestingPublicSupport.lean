import TaxLaw.PrivateFoundationCharters
namespace TaxLaw.EntityIncomeLaw
open Lean
inductive SupportItem where
   | giftGrantContributionOrFee (amount : Nat)
   | nonUnrelatedFunctionGross (amount : Nat)
   | unrelatedNet (regular : Bool) (amount : Nat)
   | interestDividendRentRoyalty (gross includedForUBIT : Nat)
   | securitiesLoanOrSimilar (gross includedForUBIT : Nat)
   | dedicatedTaxRevenues (amount : Nat)
   | governmentFacilitiesOrServices (generallyFree : Bool) (value : Nat)
   | gainOnCapitalAsset | valueOfTaxExemption | other
   deriving Repr,ToJson,FromJson

inductive SupportCharacter where
   | support (value : Nat)
   | grossInvestment (value : Nat)
   | noListedInclusion | excluded
   deriving Repr,ToJson,DecidableEq

/-- Support is non-exhaustively defined. An unlisted item calls
    for separate review. UBIT net income is entered separately,
    without also including that share as investment income. -/
def incomeKind (ca : Bool) : SupportItem → SupportCharacter
   | .giftGrantContributionOrFee v | .nonUnrelatedFunctionGross v | .unrelatedNet _ v
   | .dedicatedTaxRevenues v | .governmentFacilitiesOrServices false v => .support v
   | .interestDividendRentRoyalty g i => .grossInvestment (g-i)
   | .securitiesLoanOrSimilar g i => if ca then .noListedInclusion else .grossInvestment (g-i)
   | .governmentFacilitiesOrServices true _ | .other => .noListedInclusion
   | .gainOnCapitalAsset | .valueOfTaxExemption => .excluded

def amountAllowed (ca : Bool) (x : SupportItem) (v : SupportCharacter) : Prop :=
   match x with
   | .giftGrantContributionOrFee n | .nonUnrelatedFunctionGross n | .unrelatedNet _ n
   | .dedicatedTaxRevenues n => v = .support n
   | .governmentFacilitiesOrServices general n =>
        (general ∧ v = .noListedInclusion) ∨ (¬general ∧ v = .support n)
   | .interestDividendRentRoyalty n x => v = .grossInvestment (n-x)
   | .securitiesLoanOrSimilar n x =>
        (¬ca ∧ v = .grossInvestment (n-x)) ∨ (ca ∧ v = .noListedInclusion)
   | .gainOnCapitalAsset | .valueOfTaxExemption => v = .excluded
   | .other => v = .noListedInclusion

theorem sources_of_support (ca : Bool) (x : SupportItem) (v : SupportCharacter) :
   some (incomeKind ca x)=some v ↔ amountAllowed ca x v := by
   cases x <;> simp [incomeKind,amountAllowed] <;> grind

def normallySupported (z : TaxExempt.SupportPeriod) :=
   if TaxExempt.usablePeriod z then some (TaxExempt.supportNow z) else none

theorem each_payer_limited (s : TaxExempt.Support) :
   TaxExempt.creditedCents s=100*s.eligibleGiftsAndMembership+
      (s.eligibleActivityGrossByPayer.map (fun n => min (100*n) (max (5000*100) s.totalDollars))).sum := rfl

theorem support_over_time (q : TaxExempt.SupportPeriod) (v : TaxExempt.PublicFinding) :
   normallySupported q=some v ↔ TaxExempt.usablePeriod q ∧
    v.currentPeriod=TaxExempt.mix (q.current::q.previousFiveMostRecentFirst.take 4) ∧
    v.priorPeriod=TaxExempt.mix q.previousFiveMostRecentFirst ∧
    (v.qualifies509a2 ↔
       (3*v.currentPeriod.publicCents>v.currentPeriod.totalCents ∧
         3*v.currentPeriod.investmentAndUnrelatedCents≤v.currentPeriod.totalCents) ∨
       (3*v.priorPeriod.publicCents>v.priorPeriod.totalCents ∧
         3*v.priorPeriod.investmentAndUnrelatedCents≤v.priorPeriod.totalCents)) ∧
    (v.privateFoundationInBoth ↔ q.wasPrivateNotTerminated ∨
          (¬q.otherPublicExclusion ∧ ¬v.qualifies509a2)) := by
    have thirds (a : TaxExempt.Mix) : TaxExempt.publicTest a ↔
       3*a.publicCents>a.totalCents ∧ 3*a.investmentAndUnrelatedCents≤a.totalCents := by
       simp [TaxExempt.publicTest]
    rw [←thirds,←thirds]
    cases v; simp [normallySupported,TaxExempt.supportNow];grind

structure Supported where
  alwaysExclusivelyAidsOneOrMoreSpecifiedEligibleOrganizations : Bool
  connectionByControlOrSupervision : Bool
  connectionThroughSharedControlOrSupervision : Bool
  connectionThroughOperation : Bool
  prohibitedDisqualifiedControl : Bool
  providesInformationToEach : Bool
  foreignSupportedOrganization : Bool
  foreignConnectionExistedAtEnactment : Bool
  taxYearNumberBeginningAfterEnactment : Nat
  acceptedGiftFromControllerOtherThanParagraph1_2or4 : Bool
  acceptedGiftFromSuchFamilyOr35PercentEntity : Bool
  deriving Repr,ToJson,FromJson

def requiredConnection (x : Supported) :=
   let n := x.taxYearNumberBeginningAfterEnactment
   (n==0 || x.providesInformationToEach) &&
     (!x.foreignSupportedOrganization || (x.foreignConnectionExistedAtEnactment && n<3))

def disqualifiedGift (x : Supported) :=
   x.acceptedGiftFromControllerOtherThanParagraph1_2or4 || x.acceptedGiftFromSuchFamilyOr35PercentEntity

def qualifiesBySupport (x : Supported) :=
   x.alwaysExclusivelyAidsOneOrMoreSpecifiedEligibleOrganizations && !x.prohibitedDisqualifiedControl &&
     (x.connectionThroughSharedControlOrSupervision ||
      (!disqualifiedGift x && (x.connectionByControlOrSupervision ||
       (x.connectionThroughOperation && requiredConnection x))))

theorem supporting_exception (x : Supported) (v : Bool) :
   some (qualifiesBySupport x)=some v ↔
      (v ↔ x.alwaysExclusivelyAidsOneOrMoreSpecifiedEligibleOrganizations ∧
          ¬x.prohibitedDisqualifiedControl ∧
        (x.connectionThroughSharedControlOrSupervision ∨
          (¬disqualifiedGift x ∧ (x.connectionByControlOrSupervision ∨
             (x.connectionThroughOperation ∧
             (0<x.taxYearNumberBeginningAfterEnactment → x.providesInformationToEach) ∧
             (x.foreignSupportedOrganization → x.foreignConnectionExistedAtEnactment ∧
                x.taxYearNumberBeginningAfterEnactment≤2)))))) := by
    cases v <;> simp [qualifiesBySupport,requiredConnection] <;> grind

def supportingExample (typeII : Bool) : Supported :=
   ⟨true,false,typeII,!typeII,false,true,false,false,19,true,false⟩
end TaxLaw.EntityIncomeLaw
