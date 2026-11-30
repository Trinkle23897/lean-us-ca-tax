import TaxLaw.FranchiseOverpaymentInterest
import TaxLaw.ClaimsOnLossAndOtherStateTax
namespace TaxLaw.StateProcedureLaw
open CodeConstructionLaw Lean
open California (Date)
open California.Statute (plusDays)

inductive IncomeDisposition where
  | warrant (issued ftbEndpoint : Date)
  | credit (allowed liabilityDue : Date)
  deriving Repr, ToJson, FromJson
def IncomeDisposition.on : IncomeDisposition → Date
  | .warrant d _ | .credit d _ => d
def IncomeDisposition.asCredit : IncomeDisposition → Bool
  | .credit .. => true | _ => false
def refundEndpoint (judgment : Bool) : IncomeDisposition → Option Date
  | .warrant issue last =>
    if last.valid && issue.valid && ReleaseRefund.submitted last 30 issue then some last else none
  | .credit allowed due =>
    if allowed.valid && (due.valid || judgment) then some (if judgment then allowed else due) else none
inductive ForeignRelief where
  | federalLaw (enacted : Date) | treaty (approved : Date) | none
  deriving Repr, ToJson, FromJson
structure FranchiseDisbursement where
  clock : IncomeClaimClock
  taxYearEnds : Date
  taxpayer : FranchiseAccount
  disposition : IncomeDisposition
  judgmentForOverpayment : Bool
  returnRequired : Bool
  renterCreditRefund17053_5j : Bool
  filedOnlyForRenterCredit : Bool
  statesTaxLiability : Bool
  claimsOtherCredits : Bool
  communicationOrVerificationNeeded : Bool
  actualOrReasonablyAssumedLiability : Bool
  bonaFideAndOrderlyDischarge : Bool
  attributableToLawOrTreatyReduction : ForeignRelief
  agentOverpayment18662Or18666 : Bool
  shownOnAmnestyArticleReturn : Bool
  alreadyDueUnderParts10_10_2_11 : Nat
  lossClaim : Option WorthlessnessClaim
  deriving Repr, ToJson, FromJson
def federalReductionDate (q : FranchiseDisbursement) : Option Date :=
  match q.attributableToLawOrTreatyReduction with
  | .none => none | .federalLaw d | .treaty d => some d
def retroactiveRefund (q : FranchiseDisbursement) :=
  q.taxYearEnds.valid && (federalReductionDate q).any (fun d => d.valid && q.taxYearEnds.stamp < d.stamp)
def genuineOverpayment (q : FranchiseDisbursement) :=
  q.renterCreditRefund17053_5j || (q.actualOrReasonablyAssumedLiability && q.bonaFideAndOrderlyDischarge)
def onlyRenterVerified (q : FranchiseDisbursement) :=
  q.filedOnlyForRenterCredit && q.renterCreditRefund17053_5j && !q.statesTaxLiability && !q.claimsOtherCredits &&
     q.communicationOrVerificationNeeded && !q.disposition.asCredit
def shortenedRefundPeriod (q : FranchiseDisbursement) :=
  let a := q.clock.returnAccount
  a.part == 10 && a.taxableYear ≥ 1982 &&
   [.individual,.joint18521,.trust,.estate].contains q.taxpayer
def graceLength (q : FranchiseDisbursement) :=
  if shortenedRefundPeriod q && !onlyRenterVerified q then 45 else 90
def refundInterestCutoff (q : FranchiseDisbursement) : Option Date := do
  let a := q.clock.returnAccount
  let filed ← a.filedOn
  guard (filed.valid && a.unextendedDue.valid)
  return plusDays (graceLength q) (Remedy.laterDate a.unextendedDue filed)
def amnestyPayment (q : FranchiseDisbursement) :=
  q.shownOnAmnestyArticleReturn && q.disposition.on.valid &&
    q.clock.returnAccount.filedOn.any (fun f => f.valid && ReleaseRefund.submitted f 180 q.disposition.on)
def promptIncomeRefund (q : FranchiseDisbursement) :=
  q.disposition.on.valid && q.clock.returnAccount.filedOn.any (fun f => f.stamp ≤ q.disposition.on.stamp) &&
    (refundInterestCutoff q).any (fun last => q.disposition.on.stamp ≤ last.stamp)
def lateRefundOrigin (q : FranchiseDisbursement) :=
  let c := q.clock
  let due := c.extension18567Or18604End.getD c.returnAccount.unextendedDue
  (withClosures due c.qualifyingClosures).any (fun last =>
    c.returnAccount.filedOn.any (fun d => d.valid && d.stamp > last.stamp))
def overpaymentInterestStart (judgment : Bool) (q : FranchiseDisbursement) : Option Date := do
  let c := q.clock
  let paid ← if advanceEstimated c.paymentKind then some c.returnAccount.unextendedDue
              else deemedEarlyPayment c.actualPayment c.prescribedPayment
  guard paid.valid
  if judgment || !lateRefundOrigin q then return paid
  let filed ← c.returnAccount.filedOn
  return Remedy.laterDate paid filed
def blocksFTBInterest (judgment : Bool) (q : FranchiseDisbursement) :=
  retroactiveRefund q || q.agentOverpayment18662Or18666 ||
    (!judgment && (!genuineOverpayment q || promptIncomeRefund q || amnestyPayment q))

-- Same half-year boundaries and daily compounding as §19521. Use the
-- published corporate schedule when the claimant is a corporation.
def creditSpans (corp : Bool) (first last : Date) : Option (List Reciprocal.Span) := do
  guard (first.valid && last.valid)
  if last.stamp ≤ first.stamp then return []
  let account := if corp then AccountType.corporation else .personal
  if last.stamp != 20270101 then return ← adjustedRefundSpans account first last
  -- The stop is exclusive, so this final day still has a published rate.
  let endYear : Date := ⟨2026,12,31⟩
  let spans ← adjustedRefundSpans account first endYear
  let bp ← publishedRateBP endYear corp
  return spans ++ [⟨1,bp,false⟩]
def limitedLossInterest (allCents restricted : Nat) (normal reduced : List Reciprocal.Span) :=
  let allowed := min restricted allCents
  let (up,down) := Reciprocal.growth normal
  let (shortUp,shortDown) := Reciprocal.growth reduced
  let numerator := (allCents-allowed)*(up-down)*shortDown + allowed*(shortUp-shortDown)*down
  let denominator := down*shortDown
  (numerator + denominator/2)/denominator
def validDisbursement (judgment : Bool) (q : FranchiseDisbursement) :=
  let c := q.clock
  let hasReturn := c.returnAccount.filedOn.any (fun f => f.stamp ≤ q.disposition.on.stamp)
  validIncomeDates c && q.taxYearEnds.valid && q.disposition.on.valid &&
    q.judgmentForOverpayment == judgment && c.actualPayment.stamp ≤ q.disposition.on.stamp &&
    (judgment || hasReturn ||
     (!q.returnRequired && !incomeWithheld c.paymentKind && !advanceEstimated c.paymentKind &&
      !q.shownOnAmnestyArticleReturn && !q.renterCreditRefund17053_5j && c.returnAccount.filedOn.isNone)) &&
    (withClosures (c.extension18567Or18604End.getD c.returnAccount.unextendedDue) c.qualifyingClosures).isSome &&
    (federalReductionDate q).all (fun d => d.valid && d.stamp ≤ q.disposition.on.stamp) &&
    q.lossClaim.all (fun w => w.clock.actualPayment == c.actualPayment &&
        w.clock.eventDate.stamp ≤ q.disposition.on.stamp &&
        w.clock.returnAccount.taxableYear == c.returnAccount.taxableYear && (worthlessClaimEnd w).isSome)
def calculatedIncomeInterest (judgment : Bool) (q : FranchiseDisbursement) : Option Nat := do
  guard (validDisbursement judgment q)
  if blocksFTBInterest judgment q || q.clock.availablePortionCents == 0 then return 0
  let first ← overpaymentInterestStart judgment q
  let last ← refundEndpoint judgment q.disposition
  let corp := q.taxpayer == .corporation
  let normal ← creditSpans corp first last
  let amount := q.clock.availablePortionCents
  match q.lossClaim.bind extendedLossGap with
  | none => return Reciprocal.interestCents amount normal
  | some (lo,hi) =>
    let w ← q.lossClaim
    let before ← creditSpans corp first (earlierDay lo last)
    let after ← creditSpans corp (Remedy.laterDate first (plusDays 1 hi)) last
    return limitedLossInterest amount (min (preservedPortion w.clock) w.attributedCents) normal (before ++ after)

def interestDisbursement : FranchiseDisbursement :=
  let r := {incomeAdvanceExample with taxableYear := 2024, unextendedDue := ⟨2025,4,15⟩,filedOn := some ⟨2025,4,15⟩}
  let c : IncomeClaimClock := ⟨r,none,.other,⟨2025,6,30⟩,r.unextendedDue,36500,.ftbMakesRefund,
     ⟨2025,7,20⟩,false,ReturnsAndCollectionLaw.activeHistory,none⟩
  ⟨c,⟨2024,12,31⟩,.individual,.warrant ⟨2025,7,20⟩ ⟨2025,7,2⟩,false,true,false,false,true,false,false,
   true,true,.none,false,false,5,none⟩
theorem half_years_and_partial_gap :
    calculatedIncomeInterest false interestDisbursement = some 15 ∧
    calculatedIncomeInterest false {interestDisbursement with taxpayer := .corporation} = some 9 ∧
    calculatedIncomeInterest false {interestDisbursement with disposition := .warrant ⟨2025,8,2⟩ ⟨2025,7,2⟩} = none ∧
    (creditSpans false ⟨2026,12,31⟩ ⟨2027,1,1⟩).map (Reciprocal.interestCents 36500) = some 7 ∧
    limitedLossInterest 36500 18250 [⟨1,800,false⟩,⟨1,700,false⟩] [⟨1,700,false⟩] = 11 :=
    by decide +kernel
end TaxLaw.StateProcedureLaw
