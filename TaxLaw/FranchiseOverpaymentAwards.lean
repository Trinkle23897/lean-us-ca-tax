import TaxLaw.FranchiseCreditInterest
namespace TaxLaw.StateProcedureLaw
open CodeConstructionLaw Lean
open California (Date)

def incomeAwardRows (src : String) (q : FranchiseDisbursement) : Plan Effect :=
  let judgment := src == "19391"
  let valid := validDisbursement judgment q
  let first := overpaymentInterestStart judgment q
  let last := refundEndpoint judgment q.disposition
  let amount := calculatedIncomeInterest judgment q
  let awarded := valid && !blocksFTBInterest judgment q
  let credit := q.disposition.asCredit
  let award := [clause awarded False (Effect.instruction "Allow daily interest at the §19521 adjusted annual rate, subject to any §19350 suspension."),
    clause amount.isSome False (.cents (amount.getD 0)),
    clause (valid && !awarded) False (.instruction "An applicable statutory exclusion prevents payment of interest."),
    clause (q.judgmentForOverpayment == judgment && amount.isNone) False
      (.review "Check payment and award dates, entitlement to interest and FTB rates for all periods.")]
  let interval (eligible : Bool) (why : String) :=
    [clause (awarded && eligible) False (Effect.instruction why),
     clause (awarded && eligible && first.isSome) False (.deadline (first.getD q.clock.actualPayment)),
     clause (awarded && eligible && last.isSome) False (.deadline (last.getD q.disposition.on))]
  let refund := interval (!credit)
    "From payment to the FTB cutoff within 30 days of the refund warrant. Include a §17053.5(j) excess credit refund."
  let rows := if judgment then
     [award ++ interval credit "For a court award use payment or collection to allowance of the judgment credit." ++ refund]
    else
     [award, interval credit "Use the due date of the credited liability. First apply credit interest against amounts due under Parts 10, 10.2 and 11." ++
       [clause (awarded && credit && amount.isSome) False
          (.cents (min (amount.getD 0) q.alreadyDueUnderParts10_10_2_11))], refund]
  ⟨src,rows⟩

def awardExclusionRows (src : String) (q : FranchiseDisbursement) : Plan Effect :=
  let covered := validDisbursement q.judgmentForOverpayment q
  let ordinary := covered && !q.judgmentForOverpayment
  let shortened := shortenedRefundPeriod q
  let verified := onlyRenterVerified q
  let cutoff := refundInterestCutoff q
  let grace (applies : Bool) (rule : String) :=
    [clause (ordinary && applies && cutoff.isSome) False (Effect.instruction rule),
     clause (ordinary && applies && cutoff.isSome) False (.deadline (cutoff.getD q.disposition.on)),
     clause (ordinary && applies && promptIncomeRefund q) False (.cents 0)]
  let rows := if src == "19341" then
    [grace (!shortened && !verified) "No §19340 interest through 90 days after the later of filing and the unextended filing deadline.",
     directRow (ordinary && q.renterCreditRefund17053_5j) "Count a §17053.5(j) excess credit refund as an overpayment.",
     grace verified "Renter-credit-only refund requiring communication or verification retains a 90-day period.",
     grace (shortened && !verified) "Part 10 individual or fiduciary from taxable year 1982. Use 45 days in subdivision (a).",
     [clause (ordinary && lateRefundOrigin q) False (.instruction "Filing after the extended deadline bars interest before filing."),
      clause (ordinary && lateRefundOrigin q) False (.deadline (q.clock.returnAccount.filedOn.getD q.disposition.on))]]
   else if src == "19325" then
    [directRow (covered && retroactiveRefund q) "No interest for tax reduced by federal enactment or treaty approval for an earlier taxable year."]
   else
    [directRow (ordinary && !genuineOverpayment q)
      "This payment did not discharge an actual or reasonably assumed liability in a bona fide and orderly manner. Exclude it from §19340 overpayments and pay no interest."]
  ⟨src,rows⟩
def enteredCredit : FranchiseDisbursement :=
  {interestDisbursement with disposition := .credit ⟨2025,7,20⟩ ⟨2025,7,2⟩}
def judgmentCredit : FranchiseDisbursement := {enteredCredit with judgmentForOverpayment := true}
def treatyCredit : FranchiseDisbursement :=
  {enteredCredit with attributableToLawOrTreatyReduction := .treaty ⟨2025,3,11⟩}
def unrelatedDeposit : FranchiseDisbursement := {enteredCredit with actualOrReasonablyAssumedLiability := false}
theorem judgment_credit_and_statutory_due :
    refundEndpoint false enteredCredit.disposition = some ⟨2025,7,2⟩ ∧
    refundEndpoint true judgmentCredit.disposition = some ⟨2025,7,20⟩ ∧
    calculatedIncomeInterest false enteredCredit = some 15 ∧
    calculatedIncomeInterest true judgmentCredit = some 141 ∧
    calculatedIncomeInterest false treatyCredit = some 0 ∧
    calculatedIncomeInterest false unrelatedDeposit = some 0 := by decide +kernel
def verifiedRenter : FranchiseDisbursement :=
  {interestDisbursement with
    disposition := .warrant ⟨2025,7,14⟩ ⟨2025,7,2⟩,
    renterCreditRefund17053_5j := true, filedOnlyForRenterCredit := true, statesTaxLiability := false,
    communicationOrVerificationNeeded := true}
theorem filing_and_renter_periods :
    let ordinary := {interestDisbursement with
      clock := {interestDisbursement.clock with actualPayment := ⟨2025,4,1⟩}}
    let extended := {ordinary.clock with
         extension18567Or18604End := some ⟨2025,5,1⟩,
         returnAccount := {ordinary.clock.returnAccount with filedOn := some ⟨2025,5,2⟩}}
    promptIncomeRefund {ordinary with disposition := .warrant ⟨2025,5,30⟩ ⟨2025,5,20⟩} ∧
    !promptIncomeRefund {ordinary with disposition := .warrant ⟨2025,5,31⟩ ⟨2025,5,20⟩} ∧
    promptIncomeRefund verifiedRenter ∧ !promptIncomeRefund {verifiedRenter with claimsOtherCredits := true} ∧
    !promptIncomeRefund {verifiedRenter with communicationOrVerificationNeeded := false} ∧
    overpaymentInterestStart false {ordinary with clock := extended} = some ⟨2025,5,2⟩ ∧
    overpaymentInterestStart false {ordinary with clock := {extended with extension18567Or18604End := some ⟨2025,5,2⟩}} =
      some ⟨2025,4,15⟩ := by decide +kernel
end TaxLaw.StateProcedureLaw
