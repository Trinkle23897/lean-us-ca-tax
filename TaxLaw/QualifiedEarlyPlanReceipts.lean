import TaxLaw.BorrowingAgainstPensionAssets
import TaxLaw.EntityAnnuitiesAndEarlyChanges
import TaxLaw.RetirementRate

namespace TaxLaw.CorporateEarningsLaw
open Lean (FromJson ToJson)
open California ReceiptsLaw

inductive SpecialEarlyReason
  | additional (item : Reason)
  | disasterRecovery (facts : RecoveryFacts)
  deriving Repr, ToJson, FromJson

structure ReturnedEarlyPayment where
  day : Date
  previous : Nat
  amount : Nat
  eligibleBeneficiaryAndRollover : Bool
  returnsToIRA : Bool
  ordinaryEligibilityToSamePlan : Bool
  deriving Repr, ToJson, FromJson

/-- A single taxable distribution, or a separately allocated portion.
    Limits already used count all plans. The plan safe harbor uses employer-group totals separately. -/
structure EarlyPlanReceipt where
  payment : Early.Withdrawal
  special : Option SpecialEarlyReason := none
  transferredPortionOfGovernment457 : Option Nat := none
  firstTwoYearsQualifiedReplacementRollover : Bool := false
  groupTotalIncludingPayment : Nat := 0
  groupDistributionCount : Nat := 1
  returned : Option ReturnedEarlyPayment := none
  change : Option ChangingSeries := none
  deriving Repr, ToJson, FromJson

def earlyReasonIndex (q : EarlyPlanReceipt) : Nat :=
  match q.special with
  | some (.disasterRecovery _) => 351
  | some (.additional item) =>
    match item with
    | .dividend404k => 279 | .phasedAnnuity => 281
    | .netIncome408d4 => 282 | .pensionLinked402A => 329
    | .reserve .. => 294 | .victim .. => 330 | .longTermCare .. => 352
  | none =>
    match q.payment.exception with
    | .ordinary | .ftbNotice => 271 | .death => 275 | .disabled72m7 => 276
    | .qualifiedPeriodic _ => 277 | .separated _ => 278 | .irsLevy => 280
    | .qualifiedMedical _ => 284 | .domesticRelationsOrder _ => 285 | .coverage .. => 286
    | .qualifiedEducation _ => 292 | .firstHome .. => 293
    | .birthOrAdoption .. => 301 | .emergency .. => 317 | .terminal .. => 347
    | .publicSafety .. => 405

def planReceiptSubject (q : EarlyPlanReceipt) :=
  let w := q.payment
  {w with included := min w.included (q.transferredPortionOfGovernment457.getD w.included)}

def extraExemption (q : EarlyPlanReceipt) : Option Nat := do
  let w := planReceiptSubject q
  if q.special.isSome then
    match w.exception with
    | .ordinary => pure ()
    | _ => none
  match q.special with
  | none => return 0
  | some (.disasterRecovery d) =>
    guard (d.paid.stamp == w.paid.stamp && d.claimed == w.included)
    return (← disaster d).reliefFromAdditionalTax
  | some (.additional item) =>
    if [279,281,329,352].contains (earlyReasonIndex q) && w.account != .employeePlan then return 0
    if earlyReasonIndex q == 282 && w.account == .employeePlan then return 0
    exemption ⟨w.paid,w.included,item⟩

def earlyGrossExempt (q : EarlyPlanReceipt) : Option Nat := do
  let w := planReceiptSubject q
  guard (screened w)
  let extra ← extraExemption q
  -- Keep event qualification separate from the age exception.
  if q.special.isSome then return extra
  if !Early.underAge w then
    match w.exception with
    | .birthOrAdoption .. | .emergency .. | .terminal .. =>
      return Early.exempt {w with birth := w.paid}
    | _ => pure ()
  return Early.exempt w

def earlyReceiptTax (ca : Bool) (q : EarlyPlanReceipt) : Option Penalty := do
  let w := planReceiptSubject q
  guard (q.transferredPortionOfGovernment457.all (fun n => w.account == .employeePlan && n ≤ q.payment.included))
  let t ← retirementTax ca w
  let extra ← extraExemption q
  let amount := min t.chargedOn (t.taxable - extra)
  let rate := if q.firstTwoYearsQualifiedReplacementRollover then (if ca then 25 else 100)
    else t.chargePerThousand
  return ⟨t.taxable,amount,rate,rate*amount⟩

def withinEmployerLimit (q : EarlyPlanReceipt) :=
  let total := max q.payment.included q.groupTotalIncludingPayment
  match q.special, q.payment.exception with
  | none, .birthOrAdoption ok day _ =>
    ok && day.stamp ≤ q.payment.paid.stamp && q.payment.paid.stamp < (ISO.afterMonths day 12).stamp &&
      total ≤ 5000
  | none, .emergency ok _ vested unrepaid added =>
    ok && added ≥ unrepaid && total ≤ min 1000 (vested-1000) && q.groupDistributionCount == 1
  | some (.additional (.victim covered day vested _)), _ =>
    covered && day.stamp ≤ q.payment.paid.stamp && q.payment.paid.stamp < (ISO.afterMonths day 12).stamp &&
      total ≤ min 10300 (vested/2)
  | _,_ => false

def earlyRefund72 (q : EarlyPlanReceipt) : Option Nat := do
  let p ← q.returned
  let n ← earlyGrossExempt q
  let r := earlyReasonIndex q
  guard (p.day.valid && p.amount+p.previous ≤ n && p.eligibleBeneficiaryAndRollover)
  if let some (.additional (.reserve _ _ _ last _)) := q.special then
    guard (p.returnsToIRA && last.stamp < p.day.stamp && p.day.stamp ≤ (ISO.afterMonths last 24).stamp)
    return p.amount
  guard ([301,317,330,347,351].contains r &&
    (r == 351 || p.returnsToIRA || p.ordinaryEligibilityToSamePlan))
  return (← ReceiptsLaw.repaid ⟨q.payment.paid,p.day,true,n,p.previous,p.amount,
    q.payment.account != .employeePlan⟩).1

def earlyExemptionRows (q : EarlyPlanReceipt) : List Finding :=
  let w := q.payment
  let r := earlyReasonIndex q
  let reason := fun (code : Nat) => instructionIf (r == code)
  let base := earlyReceiptTax false q
  let waived := base.map (fun t => t.taxable-t.chargedOn)
  let n := (earlyGrossExempt q).getD 0
  let safe := withinEmployerLimit q
  let repaid := earlyRefund72 q
  let ira := w.account != .employeePlan
  [shareIf base.isSome ((base.map (·.additionalInMills)).getD 0) 1000 ++ reviewIf base.isNone "Verify account, dates and the single reason applicable to this taxable portion.",
   optionalAmount waived,
   instructionIf true "Test the listed reasons for the taxable amount paid.",
   dateIf w.birth.valid (ISO.afterMonths w.birth 714),
   reason 275 "Permit beneficiary or estate payments on or after death.",
   reason 276 "Use section 72(m)(7) disability.",
   reason 277 "Exempt substantially equal life or joint-life payments at least annually, including life expectancy.",
   amountIf (r == 278 || r == 405) n ++ instructionIf (r == 278) "Apply the age-55 separation rule to employer benefits.",
   reason 279 "Section 404(k) stock dividend.",
   reason 280 "Federal levy on the qualified plan.",
   reason 281 "Permit phased retirement annuities under the cited civil service provisions.",
   reason 282 "Net income distributed with a section 408(d)(4) returned contribution.",
   reason 277 "Permit annuity form and deem payments meeting 401(a)(9) substantially equal.",
   amountIf (r == 284) n ++ reason 284 "Limit to medical deductions under 213 disregarding itemization, after the general, order and coverage exceptions.",
   amountIf (r == 285) n ++ reason 285 "Use qualified domestic relations order payments to the alternate payee.",
   reason 286 "Exempt IRA distributions after separation for health premiums.",
   reason 286 "Require twelve consecutive weeks of unemployment compensation due to separation.",
   reason 286 "Count the payment year and next year.",
   amountIf (r == 286) n ++ reason 286 "Apply 213(d)(1)(D) for self, spouse and dependents ignoring 152(b)(1), (b)(2), and (d)(1)(B).",
   reason 286 "End relief after sixty days of new employment.",
   reason 286 "Include self-employment if eligible but for self-employment under regulations.",
   amountIf (r == 292) n ++ reason 292 "Use qualified higher education for remaining IRA dollars after medical relief and exclusions in (A), (C) and (D).",
   amountIf (r == 293) n ++ reason 293 "Apply the first-home exception after general, order, insurance, medical and education exceptions.",
   amountIf (r == 294) n,
   optionalAmount (if r == 294 then repaid else none) ++ reason 294 "Repay no more than the qualified amount to own IRA within two years after active duty. Omit contribution caps and deny deduction.",
   reason 294 "Apply reservist tests cumulatively.",
   reason 294 "Use IRA or 402(g)(3)(A) or (C) or 501(c)(18)(D)(iii) salary deferrals.",
   reason 294 "Require reserve call for at least 180 days or indefinite service.",
   reason 294 "Count distributions from the order through the last active day.",
   reason 294 "Require call after September 11, 2001. Preserve at least two years after enactment for repayment.",
   reason 301 "Exempt birth or adoption withdrawals.",
   amountIf (r == 301) n ++ reason 301 "Limit each person's withdrawals to $5,000 for each birth or adoption.",
   reason 301 "Check the event and child.",
   reason 301 "Measure one year beginning on birth or final adoption.",
   reason 301 "Exclude spouse's child and require age below 18 or inability to support oneself.",
   instructionIf (r == 301 && safe) "Protect the plan when employer-group withdrawals stay within $5,000 for the event.",
   reason 301 "Aggregate employers under section 414(b), (c), (m), or (o).",
   optionalAmount (if r == 301 then repaid else none),
   reason 301 "Non-IRA repayments require ordinary eligibility and distributions from that plan sufficient to cover repayments.",
   reason 301 "Deem a timely direct trustee transfer for non-IRA distributions repaid.",
   reason 301 "Deem a timely direct section 408(d)(3) trustee transfer for IRA distributions repaid.",
   reason 301 "Apply the special plan rules.",
   reason 301 "Include eligible section 402(c)(8)(B) plans except defined benefit plans.",
   reason 301 "Disregard eligible-rollover treatment under 401(a)(31), 402(f) and 3405.",
   reason 301 "Require name, age and TIN on the return.",
   reason 301 "Satisfy the specified section 401(k), 403(b) and 457(d) payment restrictions.",
   reason 317 "Exempt emergency personal expense distributions.",
   reason 317 "Limit to one per person each calendar year.",
   amountIf (r == 317) n,
   reason 317 "Limit to vested value or IRA interest above $1,000.",
   reason 317 "Cap at $1,000.",
   reason 317 "Require non-DB eligible plan and unforeseeable or immediate necessary personal or family expenses. Allow written certification subject to Treasury exceptions for contrary knowledge and misrepresentation.",
   instructionIf (r == 317 && safe) "Protect the plan when the employer group respects the count and amount limits.",
   optionalAmount (if r == 317 then repaid else none),
   reason 317 "Restrict further amounts under the same plan for the following three calendar years.",
   reason 317 "Lift restriction on full repayment.",
   reason 317 "Alternatively require new elective deferrals and employee contributions, or IRA additions, covering the unpaid amount.",
   reason 317 "Apply the same withholding, notice and plan distribution treatment as birth withdrawals.",
   reason 329 "Exempt pension-linked emergency savings account payments.",
   reason 330 "Exempt eligible withdrawals by domestic abuse victims.",
   amountIf (r == 330) n,
   reason 330 "Use the indexed $10,000 ceiling.",
   reason 330 "Also limit to half the present value of the vested benefit.",
   reason 330 "Check timing and source.",
   reason 330 "Use a one-year interval beginning on abuse by a spouse or domestic partner.",
   reason 330 "Include physical, sexual, psychological, emotional and economic abuse, coercion and abuse of family.",
   instructionIf (r == 330 && safe) "Protect employer-group plans within the aggregate limit.",
   optionalAmount (if r == 330 then repaid else none),
   reason 330 "Apply the specified plan and payment rules.",
   reason 330 "Exclude defined benefit plans and those governed by 401(a)(11) and 417.",
   reason 330 "Disregard eligible-rollover treatment under 401(a)(31), 402(f) and 3405.",
   reason 330 "Certification satisfies the specified 401(k), 403(b) and 457(d) distribution tests.",
   reason 330 "Index after 2024.",
   reason 330 "Multiply the base cap by the cost of living increase.",
   reason 330 "Use section 1(f)(3) with the 2023 base year.",
   amountIf (r == 330) 10300 ++ reason 330 "Round the limit to the nearest $100.",
   reason 347 "Require physician certification on or before payment.",
   reason 347 "Apply the 101(g)(4)(A) definition using 84 months.",
   reason 347 "Require prescribed evidence to the plan administrator.",
   optionalAmount (if r == 347 then repaid else none),
   amountIf (r == 351) n,
   amountIf (r == 352) n ++ reason 352 "Apply section 401(a)(39) to payments after December 29, 2025.",
   reason 352 "Require a joint return when the employee's spouse is insured.",
   reason 352 "Exclude from eligible rollovers for direct transfer, notice and withholding requirements.",
   instructionIf ira "Neither separation at age 55 nor QDRO alone exempts IRA payments.",
   instructionIf (!ira && r == 277) "The exempt trust or employer contract series must begin after separation."]

def earlyCoverageAtYearEnd (day : Nat) (joint : Bool) : EarlyPlanReceipt :=
  {payment := ⟨.employeePlan,⟨1984,2,18⟩,⟨2025,12,day⟩,1300,100,.ordinary⟩,
   special := some (.additional (.longTermCare true true joint))}

theorem last_december_days_allow_certified_joint_spousal_coverage :
    (earlyReceiptTax false (earlyCoverageAtYearEnd 29 true)).map (·.additionalInMills) = some 130000 ∧
    (earlyReceiptTax false (earlyCoverageAtYearEnd 30 true)).map (·.additionalInMills) = some 0 ∧
    (earlyReceiptTax false (earlyCoverageAtYearEnd 30 false)).map (·.additionalInMills) = some 130000 := by decide +kernel
end TaxLaw.CorporateEarningsLaw
