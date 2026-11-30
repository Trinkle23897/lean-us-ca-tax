import TaxLaw.CaliforniaTaxDeposits
namespace TaxLaw.StateProcedureLaw
open CodeConstructionLaw Lean
open California (Date)
def disputableEstimate (x : DisputedTaxBasis) :=
  x.specifiedCalculationAndBasis && x.reasonableMethod && x.incomeGainLossDeductionOrCredit &&
    x.reasonablePosition && x.reasonablyBelievesAgencyHasReasonableChallenge
def proposedTaxFloor (x : DisputedTaxBasis) (day : Date) :=
  ((x.firstNpaWithReview.filter (fun n => n.1.valid && n.1.stamp ≤ day.stamp)).map (·.2)).getD 0
def maximumInDispute (x : DisputedTaxBasis) (day : Date) :=
  max (proposedTaxFloor x day) (if disputableEstimate x then x.estimatedMaximumCents else 0)
def interestStartForDeposit (q : DepositAccount) (d : Date) : Option Date := do
  let x := q.disputed
  let identified ← x.identifiedInWritingOn
  guard (identified.valid && identified.stamp ≤ q.asOf.stamp &&
     (disputableEstimate x || (x.copiedFirstNpa && proposedTaxFloor x identified > 0)))
  return Remedy.laterDate identified d
def traceDepositReturn (principal disputable returned : Nat) (usedOrHeld : Option Nat) : Option Nat := do
  guard (disputable ≤ principal && returned ≤ principal)
  let least := returned-(principal-disputable)
  let most := min returned disputable
  let some elsewhere := usedOrHeld | if least == most then return least else none
  guard (elsewhere ≤ disputable && least ≤ disputable-elsewhere && disputable-elsewhere ≤ most)
  return disputable-elsewhere
def disputedDepositReturned (q : DepositAccount) (d : Date) (principal returned : Nat) : Option Nat := do
  let x := q.disputed
  guard (x.identifiedInWritingOn.all Date.valid && x.firstNpaWithReview.all (fun n => n.1.valid))
  let some whenIdentified := interestStartForDeposit q d | return 0
  let maximum := maximumInDispute x whenIdentified
  guard (x.amountAttributedToOtherDepositsCents ≤ maximum)
  let amount := min principal (maximum-x.amountAttributedToOtherDepositsCents)
  traceDepositReturn principal amount returned x.disputedAmountUsedOrHeldCents

-- Reading §6603(d)(4) with §19521(a)(2): remove the ordinary three
-- percentage point spread to recover the state half-year short-term rate.
-- FTB Notice 2005-6 calls the rate the statutory overpayment rate.
def returnedDepositInterest (q : DepositAccount) (d : Date) (amount : Nat) : Option Nat := do
  if amount == 0 then return 0
  let first ← interestStartForDeposit q d
  let check ← q.checkDate
  let stop ← q.interestStopsOn
  guard (check.valid && stop.valid && check.stamp ≤ q.asOf.stamp && first.stamp ≤ stop.stamp &&
    (q.usedForFinalTaxCents == 0 || q.appliedOn.any (fun d => d.stamp ≤ check.stamp)) &&
    stop.stamp ≤ check.stamp && civilDay check - civilDay stop ≤ 30)
  let spans ← personalSpans first stop
  guard (spans.all (·.annualBP ≥ 300))
  let short := spans.map fun s => {s with annualBP := s.annualBP-300}
  return Reciprocal.interestCents amount short

inductive TaxDepositEffect where
  | instruction (rule : String)
  | review (issue : String)
  | account (accepted used requiredReturn balanceCents : Nat)
  | treatedAsPaid (purpose cents : Nat) (day : Date)
  | disputeLimit (noticeFloor maximumCents : Nat)
  | shortTermInterest (principal cents : Nat)
  | redesignated (day : Date)
  deriving Repr, DecidableEq, ToJson, FromJson
def taxDepositRows (src : String) (q : DepositAccount) : Plan TaxDepositEffect :=
  let chosen := selectedDeposit q
  let day := (chosen.map (·.2)).getD q.asOf
  let active := chosen.isSome
  let deposited := (chosen.map (fun (x,_) => receiptPrincipal x)).getD 0
  let used := (chosen.map (fun (x,_) => depositUsed q (x,q.selected))).getD 0
  let returned := (chosen.map (fun (x,_) => depositReturn q (x,q.selected))).getD 0
  let specified := specifiedAsPayment q day
  let identified := (interestStartForDeposit q day).getD day
  let principal := disputedDepositReturned q day deposited returned
  let interest := principal.bind (returnedDepositInterest q day)
  let special := active && [19306,19335,19384].contains q.paymentFor
  let badStatement := q.writtenDesignationForSelected.any (fun w =>
    !w.writtenSpecificationToFTB.valid || w.writtenSpecificationToFTB.stamp < day.stamp)
  let remnant := deposited-used-returned
  let pays (amount : Nat) (d : Option Date) :=
    clause (special && amount > 0 && d.isSome) False
      (TaxDepositEffect.treatedAsPaid q.paymentFor amount (d.getD day))
  ⟨src,[
    [clause active False (.instruction "Apply §6603. Unless the taxpayer directs otherwise, use deposits in order. Return unused deposits on written request in reverse order, subject to a collection jeopardy finding."),
     clause active False (.account deposited used returned remnant),
     clause (active && used > 0) False (.treatedAsPaid 6601 used day),
     clause (active && returned > 0 && interest.isSome) False
        (.shortTermInterest (principal.getD 0) (interest.getD 0)),
     clause (active && returned > 0 && interest.isNone) False
        (.review "Trace the disputable portion and verify the check date, interest cutoff and short-term rate period."),
     clause (special && !badStatement && specified.isNone && remnant > 0) False
        (.instruction "Unapplied balance has not started the payment-based refund or litigation period."),
     clause (!active) False (.review "Verify method of designation, return filing, assessment, receipt order and available principal.")],
    [clause (special && specified.isSome) False (.instruction "Written specification to FTB counts for the designated refund, conversion or suit provision."),
     pays remnant specified,
     clause (special && (badStatement || (specified.isSome && returned > 0))) False
       (.review "Reconcile designation dates and any separate withdrawal and conversion requests for this deposit.")],
    [clause (special && used > 0) False (.instruction "For the amount used, count application to final tax or an earlier written designation."),
     pays used (earlierPayment specified q.appliedOn)],
    [clause active False (.instruction "Substitute the Article 3 notice of proposed deficiency for the federal 30-day letter. Pay deposit interest only on the disputable portion returned."),
     clause active False (.disputeLimit (proposedTaxFloor q.disputed identified)
        (maximumInDispute q.disputed identified))],
    [clause (chosen.any (fun (x,_) => x.kind == .cashBond)) False (.redesignated day)]]⟩
def oldCashBond := UnappliedReceipt.mk .cashBond ⟨2005,7,4⟩ false 20000 0 true (some ⟨2005,12,1⟩) none
set_option maxRecDepth 16000 in
theorem interest_and_claim_dates_differ :
    let q := {depositedWithFTB with selected := 0}
    let s := {q with writtenDesignationForSelected := some ⟨⟨2026,5,20⟩,[19306]⟩}
    claimAt (decidePlan (taxDepositRows "19041.5" q)) 0 2 =
      some (.enacted (.treatedAsPaid 6601 9000 ⟨2026,5,4⟩)) ∧
    claimAt (decidePlan (taxDepositRows "19041.5" q)) 2 1 =
      some (.enacted (.treatedAsPaid 19306 9000 ⟨2026,5,29⟩)) ∧
    claimAt (decidePlan (taxDepositRows "19041.5" s)) 2 1 =
      some (.enacted (.treatedAsPaid 19306 9000 ⟨2026,5,20⟩)) ∧
    effectiveTaxDeposit {q with filed := ⟨2005,4,1⟩} oldCashBond = some ⟨2005,12,1⟩ ∧
    traceDepositReturn 100 80 40 none = none ∧ traceDepositReturn 100 80 40 (some 50) = some 30 ∧
    claimAt (decidePlan (taxDepositRows "19041.5" depositedWithFTB)) 0 3 =
      some (.enacted (.shortTermInterest 6000 4)) := by decide +kernel
end TaxLaw.StateProcedureLaw
