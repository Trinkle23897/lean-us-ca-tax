import TaxLaw.GovernmentClaim
import TaxLaw.IndividualEstimateLaw

namespace TaxLaw.IncomeDeductionsLaw
open Lean CodeConstructionLaw
open LiteralLaw (ThirdParty TaxpayerTime ReturnedAmount payback returnDates isTax repayable)

-- Each amount is one refund or credit subject to one pair of claim and suit periods.
-- "paid" is the controlling payment date, which need not be the check issue date.
def errorRows (x : ReturnedAmount) : List EstimateLine :=
  let d := x.terms
  let valid := returnDates x
  let tax := valid && isTax x
  let result := payback x
  [taxLine (valid && result.erroneous6514) "The refund is erroneous under §6514(a)." ++
     taxLine (tax && x.creditInstead && Remedy.wrong d) "The credit is void under §6514(a)." ++
     missingEstimate (!valid) "Check the controlling payment date and the date of suit.",
   taxUnless (tax && d.paidBeyondClaimPeriod) d.claimTimely "Issued after the claim period without a timely claim.",
   taxUnless (tax && d.claimTimely && d.claimDenied && d.issuedBeyondSuitPeriod)
     d.timelySuit "Issued after the suit period following disallowance.",
   quarterDate (valid && result.erroneous6514) (Remedy.suitBy d) ++
     installmentLine (valid && result.usMayRecoverUnder7405a) result.recoveryPrincipalCents,
   taxLine (x.creditInstead && d.creditAgainst6401aTimeBar) "Credit against a §6401(a) time-barred liability is void."]

def refundInterestLine (x : ReturnedAmount) : EstimateLine :=
  let accrue := returnDates x && (payback x).bearInterest6621From.isSome
  quarterDate accrue x.terms.paid ++
   installmentLine accrue x.principalCents ++
   taxLine accrue "Accrue underpayment interest at §6621 rates from payment. Check §6404(e)(2) abatement separately." ++
   missingEstimate (!returnDates x) "Verify chronology and date of payment."

def recoveryTimeLine (x : ReturnedAmount) : EstimateLine :=
  let canSue := returnDates x && repayable x
  let extension := x.terms.fraudOrMaterialMisrepresentationCaused
  taxUnless canSue extension "Two years from making the refund." ++
    taxLine (canSue && extension) "Five years. Fraud or a material misrepresentation induced at least part of the refund." ++
    quarterDate canSue (Remedy.suitBy x.terms) ++
    taxLine (canSue && !LiteralLaw.recoverableInTime x) "Outside the §6532(b) period." ++
    missingEstimate (!returnDates x) "Verify chronology and date of payment."

def erroneousRecoveryRows (x : ReturnedAmount) : List EstimateLine :=
  let valid := returnDates x
  let result := payback x
  [installmentLine (valid && result.usMayRecoverUnder7405a) result.recoveryPrincipalCents,
   [clause (valid && LiteralLaw.recoverableInTime x && x.terms.independentlyErroneous)
      result.erroneous6514 (.cents result.recoveryPrincipalCents)],
   refundInterestLine x,recoveryTimeLine x]

inductive FederalSuitPeriod where
  | taxpayer (caseFacts : TaxpayerTime)
  | government (caseFacts : ReturnedAmount)
  | thirdParty (caseFacts : ThirdParty)
  deriving Repr, ToJson, FromJson

-- §6532(a), (b) and (c) govern suits by three distinct actors.
def federalSuitRows (x : FederalSuitPeriod) : List EstimateLine :=
  let taxpayer := match x with | .taxpayer t => some t | _ => none
  let levy := match x with | .thirdParty t => some t | _ => none
  let t := taxpayer.getD ⟨⟨0,0,0⟩,⟨0,0,0⟩,false,false,.neither,none,false⟩
  let l := levy.getD ⟨⟨0,0,0⟩,⟨0,0,0⟩,none,false,none⟩
  let ready := taxpayer.isSome && LiteralLaw.taxTimeline t
  let hasLevy := levy.isSome && LiteralLaw.levyChronology l
  let waiver := match t.trigger with | .writtenWaiverFiled _ => true | _ => false
  let changed := (LiteralLaw.filingToExtend l).isSome
  let reply := (LiteralLaw.federalCutoff t).getD t.onDate
  let cut := LiteralLaw.timeThrough l
  let government := match x with
    | .government a => recoveryTimeLine a
    | _ => []
  [taxUnless (ready && !t.title11Section505Substitution &&
      t.onDate.stamp ≤ (LiteralLaw.firstWait t).stamp) t.decisionByTimeOfSuit "Within the six-month waiting period." ++
     quarterDate (ready && !t.decisionByTimeOfSuit) (LiteralLaw.firstWait t) ++
     quarterDate (ready && (LiteralLaw.federalCutoff t).isSome) reply ++
     taxLine (ready && LiteralLaw.taxTime t) "The timing conditions of §6532(a) are met." ++
     taxLine (ready && (LiteralLaw.federalCutoff t).isSome && t.onDate.stamp > reply.stamp)
       "The last day to sue on this portion has passed." ++
     missingEstimate (taxpayer.isSome && !ready) "Check filing, decision, waiver, notice and extension.",
   quarterDate (ready && t.writtenMutualExtensionThrough.isSome) reply,
   quarterDate (ready && waiver) (t.trigger.start.getD t.onDate),
   taxLine (ready && t.reconsidered && !waiver && t.trigger.start.isSome) "Reconsideration leaves the notice period intact.",
   quarterDate (ready && t.title11Section505Substitution) (LiteralLaw.firstWait t),
   taxLine (match x with | .government _ => true | _ => false) "Apply §7405 to recovery by the United States." ++ government,
   quarterDate hasLevy (LiteralLaw.initialPeriod l) ++
     taxUnless (hasLevy && l.onDate.stamp > (LiteralLaw.initialPeriod l).stamp)
       (l.onDate.stamp ≤ cut.stamp) "Outside the §7426 suit period." ++
     missingEstimate (levy.isSome && !hasLevy) "Verify levy date, return request and related notice. Check the earlier regime for old levies.",
   quarterDate (hasLevy && changed) cut ++
     taxLine (hasLevy && changed && l.onDate.stamp ≤ cut.stamp) "Within the period after the §6343(b) request."]

def wrongCheck (induced : Bool) : ReturnedAmount :=
  ⟨⟨false,true,false,false,false,false,true,induced,⟨2023,11,6⟩⟩,
    .internalRevenueTax,false,false,1200000,⟨2025,11,7⟩⟩

def wrongfulLevy : ThirdParty :=
  ⟨⟨2023,4,18⟩,⟨2025,6,2⟩,some ⟨2025,2,4⟩,true,some ⟨2025,3,4⟩⟩

theorem recovery_inducement :
    (payback (wrongCheck false)).recoveryPrincipalCents = 0 ∧
    (payback (wrongCheck true)).recoveryPrincipalCents = 1200000 ∧
    (payback (wrongCheck true)).usMayRecoverUnder7405a = true ∧
    (payback (wrongCheck true)).usMayRecoverUnder7405b = false ∧
    (payback (wrongCheck true)).bearInterest6621From = some ⟨2023,11,6⟩ ∧
    LiteralLaw.timeThrough wrongfulLevy = ⟨2025,9,4⟩ := by decide

theorem same_check_not_added_twice (x : ReturnedAmount) :
    (if (payback x).usMayRecoverUnder7405a then x.principalCents else 0) +
    (if (payback x).usMayRecoverUnder7405b then x.principalCents else 0) =
    (payback x).recoveryPrincipalCents := by
  have one := LiteralLaw.not_two_recoveries x
  have total := (LiteralLaw.own_terms x).2.2.2.2.2.2
  cases a : (payback x).usMayRecoverUnder7405a <;>
    cases b : (payback x).usMayRecoverUnder7405b <;> simp_all

end TaxLaw.IncomeDeductionsLaw
