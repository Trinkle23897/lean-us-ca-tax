import TaxLaw.ReviewProcedureCommon
import TaxLaw.ExciseReimbursement

namespace TaxLaw.ReviewProcedure
open Lean CodeConstructionLaw StateProcedureLaw
open California (Date)

def ceilingCents (denial state : Bool) (q : HearingCosts) :=
  ((feeEvidence denial state q).items.map (TraderRights.supported false)).sum

-- The board specifies the amount. A proposal exceeding the ceiling needs
-- correction, even when the upper bound can already be calculated.
def payableAward (denial state : Bool) (q : HearingCosts) : Option Nat := do
  guard (q.clockDate.valid && clockApplies denial q.clock && q.expenses.all (·.incurred.valid))
  let n ← hearingFee denial state q
  guard (q.specificAwardCents == some n && publicationMet q)
  return n

def firstEffective (q : HearingCosts) :=
  (q.publicFrom.filter Date.valid).map (California.Statute.plusDays 10)

def hearing (denial state : Bool) (q : HearingCosts) : Findings :=
  let validClock := q.clockDate.valid && clockApplies denial q.clock
  let validCosts := validClock && q.expenses.all (·.incurred.valid)
  let cost := ceilingCents denial state q
  let proposed := q.specificAwardCents.isSome
  let awarded := payableAward denial state q
  [showIf (!validClock) (.missing (if denial
    then "Determination or jeopardy notice date, or refund denial date."
    else "Determination or jeopardy notice date, or refund claim date.")),
   showIf (validClock && !validCosts) (.missing "Incurrence dates for the claimed expenses."),
   showIf validCosts (.units "supported hearing expenses in cents" cost),
   showIf (validCosts && q.specificAwardCents.any (· > cost))
     (.barred "Award above the supported total. Reconsider the amount and publish any revised proposal."),
   showIf (!proposed) (.missing "Agency award of a specific amount."),
   showIf proposed (.finding "Timely claim and required findings" (hearingFee denial state q).isSome),
   showIf (proposed && (firstEffective q).isSome)
     (.date ((firstEffective q).getD q.finalDecision)),
   showIf (proposed && !(publicationMet q))
     (.duty "Establish ten continuous days of public availability before the proposed award takes effect."),
   showIf awarded.isSome (.cents (awarded.getD 0))]

def documentedCosts (denial state : Bool) : HearingCosts :=
  { dividedHearing with
    clock := if denial then .refundDenial else .refundClaim
    expenses := [⟨⟨2024,2,1⟩,true,true,true,600,500⟩,
                 ⟨⟨2024,2,2⟩,true,true,state,400,500⟩]
    specificAwardCents := some 400
    effective := some ⟨2026,3,11⟩ }

def hearingRule (denial state : Bool) :=
  ReviewEvidence.rule (hearing denial state) (documentedCosts denial state)

theorem no_overpayment (denial state : Bool) (q : HearingCosts) (n : Nat)
    (h : hearingFee denial state q = some n) : n ≤ ceilingCents denial state q :=
  SharedRemedies.hearing_cost_limit _ _ _ h

set_option maxRecDepth 10000 in
theorem amount_clock_and_public_record (denial state : Bool) :
    let q := documentedCosts denial state
    payableAward denial state dividedHearing = none ∧
    payableAward denial state {q with specificAwardCents := some 401} = none ∧
    payableAward denial state {q with effective := some ⟨2026,3,10⟩} = none ∧
    payableAward denial state q = some 400 := by
  cases denial <;> cases state <;> decide +kernel

theorem refund_trigger_and_mixed_issues :
    ceilingCents false false dividedHearing = 400 ∧
    ceilingCents true false dividedHearing = 0 ∧
    ceilingCents false true dividedHearing = 0 ∧
    ceilingCents true false {dividedHearing with clock := .refundDenial} = 400 := by decide +kernel
end TaxLaw.ReviewProcedure
