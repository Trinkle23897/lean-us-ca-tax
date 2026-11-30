import TaxLaw.FranchiseOverpaymentRecipients
import TaxLaw.Unincorporated
namespace TaxLaw.StateProcedureLaw
open CodeConstructionLaw Lean
open California (Date)

inductive BenefitLaw where
  | usBank548 | caConstitution | usLaw | usConstitution | other
  deriving Repr, DecidableEq, ToJson, FromJson
inductive BenefitFinding where
  | invalid | discriminatory | unfairApportionment | other
  deriving Repr, DecidableEq, ToJson, FromJson
inductive TaxPreference where
  | deduction | credit | exclusion | fee | other
  deriving Repr, DecidableEq, ToJson, FromJson
inductive RelativeTaxStatus where
  | favored | disfavored | other
  deriving Repr, DecidableEq, ToJson, FromJson
structure AdjudicatedBenefit where
  law : BenefitLaw
  finding : BenefitFinding
  finalOn : Option Date
  preference : TaxPreference
  part : Nat
  sectionNumber : String
  status : RelativeTaxStatus
  taxImposedChapter2OfPart11 : Bool
  againstNationalBankingAssociation : Bool
  invalidatedProvisionAmendedOrAddedBy2021Ch114 : Bool
  originalAllowance : Date
  reconsiderOn : Date
  originallyAssessedCents : Nat
  -- Other provisions supply the liability after removing the preference.
  taxWithoutPreferenceCents : Nat
  feePaidCents : Nat
  assessedInterestCents : Nat
  assertedDiscriminationOrUnfairness : Bool
  refundClaim : Option Date
  lastRefundClaimDate : Date
  refundSuit : Option Date
  suitFinal : Option Date
  necessaryReliefCents : Nat
  relievedUnder19393Cents : Nat
  arisesFromLitigationPendingAtEnactment : Bool
  californiaIncomeUnderCh381Dollars : Nat
  interestOnRecomputedFeeCents : Nat
  deriving Repr, ToJson, FromJson
def adjudicationEffective (q : AdjudicatedBenefit) :=
  q.reconsiderOn.valid && q.originalAllowance.valid && q.originalAllowance.stamp ≤ q.reconsiderOn.stamp &&
   q.finalOn.any (fun d => d.valid && d.stamp ≤ q.reconsiderOn.stamp)
def constitutionalOrFederal (law : BenefitLaw) :=
  law == .caConstitution || law == .usLaw || law == .usConstitution
def favoredRecomputation (q : AdjudicatedBenefit) :=
  adjudicationEffective q && q.status == .favored && q.taxImposedChapter2OfPart11 &&
    (q.part == 10 || q.part == 11) && [.deduction,.credit,.exclusion].contains q.preference &&
    ((q.law == .usBank548 && q.againstNationalBankingAssociation && q.finding == .discriminatory) ||
     (constitutionalOrFederal q.law && (q.finding == .invalid || q.finding == .discriminatory)))
def excludedFilmProvision (q : AdjudicatedBenefit) :=
   q.reconsiderOn.stamp ≥ 20210721 && q.invalidatedProvisionAmendedOrAddedBy2021Ch114 &&
     ["17053.98","17053.99","23698"].contains q.sectionNumber
-- Stats. 2007, ch. 381, §4(c)-(d) addresses already-filed suits and
-- litigation pending at enactment. The amended §17942(b)(1)(B) base
-- must include the California allocation and apportionment adjustments.
def openLLCSuit (q : AdjudicatedBenefit) :=
  q.reconsiderOn.stamp ≥ 20071010 &&
    q.refundSuit.all (fun d => d.valid && d.stamp ≤ q.reconsiderOn.stamp &&
      (d.stamp ≥ 20071010 || q.suitFinal.all (fun f => f.valid && f.stamp > 20071010))) &&
    q.suitFinal.all (fun f => f.valid && q.refundSuit.any (fun d => d.stamp ≤ f.stamp))
def disfavoredRecomputation (q : AdjudicatedBenefit) :=
  adjudicationEffective q && openLLCSuit q && q.status == .disfavored &&
    q.preference == .fee && q.sectionNumber == "17942" && constitutionalOrFederal q.law &&
    (q.finding == .discriminatory || q.finding == .unfairApportionment) &&
    q.assertedDiscriminationOrUnfairness && q.lastRefundClaimDate.valid &&
    q.refundClaim.any (fun d => d.valid && d.stamp ≤ q.reconsiderOn.stamp && d.stamp ≤ q.lastRefundClaimDate.stamp)
def residualLLCRefund (q : AdjudicatedBenefit) :=
  let paid := q.feePaidCents + q.assessedInterestCents
  let necessary := q.necessaryReliefCents - q.relievedUnder19393Cents
  let under2007 := 100 * California.Enterprise.llcFee q.californiaIncomeUnderCh381Dollars +
     q.interestOnRecomputedFeeCents
  min necessary (if q.arisesFromLitigationPendingAtEnactment then paid-under2007 else paid)
def invalidPreferenceRows (src : String) (q : AdjudicatedBenefit) : Plan Effect :=
  let yes := favoredRecomputation q
  let exc := excludedFilmProvision q
  let recompute := disfavoredRecomputation q
  let change := (Int.ofNat q.taxWithoutPreferenceCents - Int.ofNat q.originallyAssessedCents)
  let rows : List (List (Norm Effect)) := if src == "19393" then
    [[clause yes exc (.instruction "FTB must disallow the preference and recompute that year's tax as of allowance. Apply original computation provisions to the difference."),
      clause yes exc (.deadline q.originalAllowance),
      clause (yes && change < 0) exc (.instruction "Decrease in tax."),
      clause (yes && change > 0) exc (.instruction "Increase in tax."),
      clause yes exc (.cents change.natAbs)],
     directRow (yes && exc) "Invalidated provision of §17053.98, §17053.99 or §23698 covered by the 2021 act is excepted."]
  else
    [[clause recompute False (.instruction "Recompute this year's LLC fee as of allowance of recomputation to the extent needed after §19393 relief. Apply original computation provisions to the original fee."),
      clause recompute False (.deadline q.reconsiderOn),
      clause recompute False (.cents (residualLLCRefund q)),
      clause (recompute && q.arisesFromLitigationPendingAtEnactment) False
        (.instruction "Apply the pending-litigation refund ceiling in 2007 chapter 381 §4(d), including assessed interest.")]]
  ⟨src, rows⟩
def feeChallengeExample : AdjudicatedBenefit :=
  ⟨.usConstitution,.unfairApportionment,some ⟨2009,7,21⟩,.fee,10,"17942",.disfavored,false,false,false,
    ⟨2005,4,15⟩,⟨2009,9,15⟩,250000,250000,250000,10000,true,some ⟨2006,6,9⟩,⟨2009,4,15⟩,
    some ⟨2006,12,15⟩,none,250000,30000,true,495000,2000⟩
def filmProvisionExample : AdjudicatedBenefit :=
  {feeChallengeExample with
    sectionNumber := "23698",preference := .credit,finding := .invalid, part := 11
    status := .favored,taxImposedChapter2OfPart11 := true
    originalAllowance := ⟨2023,5,15⟩,finalOn := some ⟨2025,7,8⟩,reconsiderOn := ⟨2025,7,10⟩
    taxWithoutPreferenceCents := 700000, invalidatedProvisionAmendedOrAddedBy2021Ch114 := true}
theorem pending_at_fee_act :
   let f := feeChallengeExample
   disfavoredRecomputation f ∧ !disfavoredRecomputation {f with suitFinal := some ⟨2007,10,9⟩} ∧
   residualLLCRefund f = 168000 ∧
   residualLLCRefund {f with arisesFromLitigationPendingAtEnactment := false} = 220000 ∧
   favoredRecomputation filmProvisionExample ∧ excludedFilmProvision filmProvisionExample ∧
   !excludedFilmProvision {filmProvisionExample with invalidatedProvisionAmendedOrAddedBy2021Ch114 := false} :=
     by decide +kernel
end TaxLaw.StateProcedureLaw
