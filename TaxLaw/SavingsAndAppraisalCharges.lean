import TaxLaw.ThirdPartyCharges
import TaxLaw.ReportingCharges
import TaxLaw.FranchiseRightsAdministration
namespace TaxLaw.StateProcedureLaw
open Lean CodeConstructionLaw
open California (Date)

inductive SavingsReport where
  | retirement17507c | medical220h | tuition17140_3bOr23711b | education23712e
  | contribution17508 (actualCents reportedCents : Nat) | form17508
  deriving Repr, ToJson, FromJson, DecidableEq
structure SavingsDefect where
  kind : SavingsReport
  taxableYearBegan : Nat
  individual : Bool
  required : Bool
  failedTimeOrManner : Bool
  showedReasonableCause : Bool
  deriving Repr, ToJson, FromJson
def mistakenContributions (q : SavingsDefect) :=
  match q.kind with | .contribution17508 actual shown => q.individual && actual < shown | _ => false
def savingsPenaltyCents (q : SavingsDefect) :=
  if !q.required || q.showedReasonableCause then 0 else
  match q.kind with
  | .contribution17508 _ _ => if mistakenContributions q then 10000 else 0
  | _ =>
    let eligible := (q.kind != .medical220h || q.taxableYearBegan ≥ 1997) &&
      (q.kind != .form17508 || q.individual)
    if eligible && q.failedTimeOrManner then 5000 else 0
def savingsReportRows (src : String) (q : List SavingsDefect) : Plan Effect :=
  let missed := q.filter (fun f => savingsPenaltyCents f > 0)
  let count := fun (k : SavingsReport) => (missed.filter (fun x => x.kind == k)).length
  let amount := fun k => [clause (count k > 0) False (Effect.cents (5000*count k))]
  let excess := (missed.filter mistakenContributions).length
  let total := 100*Preparers.taxFavored (missed.length - excess, excess, 0)
  ⟨src,[directRow true "Total across reporting and contribution duties after reasonable-cause exclusions." ++
      [clause True False (.cents total)],
    amount .retirement17507c,amount .medical220h,amount .tuition17140_3bOr23711b,amount .education23712e,
    directRow (excess > 0) "Individual contribution overstatement.",
    directRow (excess > 0) "Required to report designated nondeductible contributions under section 17508.",
    [clause (excess > 0) False (.cents (10000*excess))],amount .form17508,
    directRow (total > 0) "Article 3 deficiency assessment procedures inapplicable."]⟩
def savingsFailures : List SavingsDefect :=
  [⟨.medical220h,1996,true,true,true,false⟩,⟨.medical220h,1997,true,true,true,false⟩,
   ⟨.contribution17508 152000 152001,2025,true,true,false,false⟩]
theorem medical_start_and_one_cent :
    savingsFailures.map savingsPenaltyCents = [0,5000,10000] := by decide +kernel

inductive ClaimedValuation where
  | valueOrBasisChapter1 | priceTransaction482 | netAdjustment482 (netAdjustmentCents grossReceiptsCents : Nat)
  | grossPensionLiabilities | estateGiftSubtitleB | disallowedConservationContribution6662b10 | other
  deriving Repr, ToJson, FromJson
structure AppraisalPenalty where
  returnOrSubmissionFiled : Date
  preparedAppraisalKnowingOrReasonablyExpectingUse : Bool
  claimedValueBasedOnAppraisal : Bool
  route : ClaimedValuation
  valueClaimed : Nat
  valueCorrect : Nat
  establishesMoreLikelyThanNotProperValue : Bool
  grossAppraisalIncomeDollars : Nat
  attributableUnderpaymentDollars : Nat
  deriving Repr, ToJson, FromJson
def appraisalMisstatement (p : AppraisalPenalty) : Bool :=
  let a := p.valueClaimed
  let b := p.valueCorrect
  match p.route with
  | .valueOrBasisChapter1 => a > b && 2*a ≥ 3*b
  | .priceTransaction482 => a != b && (a ≥ 2*b || 2*a ≤ b)
  | .netAdjustment482 net receipts => net > 500000000 || 10*net > receipts
  | .grossPensionLiabilities => a > b && a ≥ 4*b
  | .estateGiftSubtitleB => a < b && 100*a ≤ 65*b
  | .disallowedConservationContribution6662b10 => p.returnOrSubmissionFiled.year ≥ 2024
  | .other => false
def appraisalCharge (p : AppraisalPenalty) :=
  Preparers.improperValue false
    ⟨p.returnOrSubmissionFiled,p.returnOrSubmissionFiled.valid && p.preparedAppraisalKnowingOrReasonablyExpectingUse,
      p.claimedValueBasedOnAppraisal && appraisalMisstatement p,p.establishesMoreLikelyThanNotProperValue,
      p.grossAppraisalIncomeDollars,p.attributableUnderpaymentDollars⟩
def appraisalPenaltyRows (src : String) (p : AppraisalPenalty) : Plan Effect :=
  let valid := p.returnOrSubmissionFiled.valid && p.returnOrSubmissionFiled.year ≥ 2011
  ⟨src,[directRow valid "Section 6695A. Greater of 10 percent of attributable underpayment or $1,000, capped at 125 percent of appraisal income." ++
      [clause valid False (.cents (appraisalCharge p))],
    directRow valid "Return or submission filed on or after January 1, 2011."]⟩
structure IdentifiedDonation where
  identificationDate : Date
  tangiblePersonalNotPubliclyTraded : Bool
  section170DeductionClaimed : Bool
  totalClaimedValueWithSimilarContributionsCents : Nat
  deductionAllowedCents : Nat
  donorBasisCents : Nat
  doneeIdentifiesRelated501Use : Bool
  personAffirmsRelatedUse : Bool
  personKnowsThatUseUnintended : Bool
  deriving Repr, ToJson, FromJson
def falseUseCharge (p : IdentifiedDonation) :=
  if p.identificationDate.valid && p.identificationDate.stamp > 20110101 &&
    p.tangiblePersonalNotPubliclyTraded && p.section170DeductionClaimed &&
    p.totalClaimedValueWithSimilarContributionsCents > 500000 && p.deductionAllowedCents > p.donorBasisCents &&
    p.doneeIdentifiesRelated501Use && p.personAffirmsRelatedUse && p.personKnowsThatUseUnintended
  then 1000000 else 0
def falseUseRows (src : String) (p : IdentifiedDonation) : Plan Effect :=
  let fee := falseUseCharge p
  ⟨src,[directRow (fee > 0) "Section 6720B charge additional to any criminal penalty." ++
       [clause (fee > 0) False (.cents fee)],
    directRow (p.identificationDate.valid && p.identificationDate.stamp > 20110101)
      "Identification after January 1, 2011."]⟩
def overvaluedProperty : AppraisalPenalty := ⟨⟨2011,1,1⟩,true,true,.valueOrBasisChapter1,150000,100000,false,600,15000⟩
def unrelatedUseExample : IdentifiedDonation := ⟨⟨2011,1,2⟩,true,true,500001,400000,150000,true,true,true⟩
theorem different_donation_and_appraisal_start :
    appraisalCharge overvaluedProperty = 75000 ∧
    appraisalCharge {overvaluedProperty with valueClaimed := 149999} = 0 ∧
    falseUseCharge unrelatedUseExample = 1000000 ∧
    falseUseCharge {unrelatedUseExample with totalClaimedValueWithSimilarContributionsCents := 500000} = 0 ∧
    falseUseCharge {unrelatedUseExample with identificationDate := ⟨2011,1,1⟩} = 0 := by decide +kernel
end TaxLaw.StateProcedureLaw
