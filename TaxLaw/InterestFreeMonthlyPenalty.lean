import TaxLaw.IncomeReturnTimeliness
namespace TaxLaw.StateProcedureLaw
open Lean CodeConstructionLaw
open California (Date)
open California.Statute (plusDays)

inductive LatePaymentDuty where
  | shown | omittedOr19051 (noticeAndDemand : Date)
  | bank19021 | llc17941Or23091 | partnership17948Or23097
  deriving Repr, DecidableEq, ToJson, FromJson
structure UnpaidTaxCharge where
  duty : LatePaymentDuty
  account : TimelinessLedger
  paymentRequired : Bool
  closures : Option (List Date)
  reasonableCause : Bool
  willfulNeglect : Bool
  applicableCorporateMinimumCents : Nat
  mathErrorTaxAndPayment : Option (Date × Option Date)
  deriving Repr, ToJson, FromJson
def delinquentPayBy (q : UnpaidTaxCharge) :=
  match q.duty with
  | .omittedOr19051 d => if d.valid then withClosures (plusDays 15 d) q.closures else none
  | _ => some q.account.lastPayment
def grossTaxDue (q : UnpaidTaxCharge) :=
  let t := q.account
  match q.duty with
  | .shown => min t.requiredTaxCents t.shownTaxCents
  | .omittedOr19051 _ => t.requiredTaxCents - t.shownTaxCents
  | _ => t.requiredTaxCents
def balanceForCharge (q : UnpaidTaxCharge) (d : Date) :=
  grossTaxDue q - q.account.creditsCents - timedPayments q.account d
def paidNinetyPercent (q : UnpaidTaxCharge) :=
  let t := q.account
  let shown := t.shownTaxCents - t.creditsCents
  let paid := timedPayments t t.originalFilingDue
  q.duty == .shown && 10 * paid ≥ 9 * shown && paid ≥ q.applicableCorporateMinimumCents
-- FTB Manual of Audit Procedures 11.11. Form 540's description of
-- the presumption is shorter. Signal divergent cases for review.
def presumedLatePayCause (q : UnpaidTaxCharge) :=
  let t := q.account
  paidNinetyPercent q &&
    t.actualFiled.any (fun f => t.originalFilingDue.stamp < f.stamp &&
      f.stamp ≤ t.lastFiling.stamp && f.stamp ≤ t.asOf.stamp) &&
    (t.taxYear > 2005 || balanceForCharge q t.lastFiling == 0) &&
    q.mathErrorTaxAndPayment.all (fun (notice,payment) => payment.any (fun p =>
      p.valid && notice.valid && p.stamp ≤ t.asOf.stamp && p.stamp ≤ (plusDays 15 notice).stamp))
def paymentCauseExcused (q : UnpaidTaxCharge) :=
  (q.reasonableCause || presumedLatePayCause q) && !q.willfulNeglect

-- For the first fractional month the base is the balance at the
-- deadline. A payment on an anniversary reduces the next month.
-- Multiples of 1/200 cent allow exact 0.5% steps before rounding.
def monthlyBases (q : UnpaidTaxCharge) (due : Date) :=
  let months := min 40 (Additions.partMonths due q.account.asOf)
  (List.range months).map (fun n => balanceForCharge q (Procedure.months due n))
def initialUnpaid (q : UnpaidTaxCharge) (due : Date) :=
  if q.paymentRequired && due.stamp < q.account.asOf.stamp && !paymentCauseExcused q
  then balanceForCharge q due else 0
structure PaymentSurcharge where
  original : Nat
  monthlyBasesSum : Nat
  stillUnpaid : Nat
  deriving Repr, DecidableEq
def lateChargeBasis (q : UnpaidTaxCharge) : Option PaymentSurcharge := do
  guard (completeTimelinessDates q.account &&
    q.mathErrorTaxAndPayment.all (fun (n,p) => n.valid && p.all Date.valid))
  let due ← delinquentPayBy q
  let base := initialUnpaid q due
  if base == 0 then return ⟨0,0,0⟩
  return ⟨base, (monthlyBases q due).sum, balanceForCharge q q.account.asOf⟩
structure PaymentPenaltyYear where
  taxYear : Nat
  asOf : Date
  penaltyNoticeIssued : Option Date
  -- Nonoverlapping liabilities. Assign each payment or credit
  -- to only one charge. Coordinate the penalties once per year.
  items : List UnpaidTaxCharge
  imposedFilingPenalty : Option NonfilingCharge
  demandPenalties : List IncomeDemandPenalty
  deriving Repr, ToJson, FromJson
def delayedYearBasis (q : PaymentPenaltyYear) : Option PaymentSurcharge := do
  guard (q.asOf.valid && q.asOf.year ≥ 1998 &&
    q.penaltyNoticeIssued.all (fun n => n.valid && n.year ≥ 1998) &&
    q.items.all (fun i => i.account.asOf == q.asOf && i.account.taxYear == q.taxYear))
  let amounts ← q.items.mapM lateChargeBasis
  return ⟨(amounts.map (·.original)).sum,(amounts.map (·.monthlyBasesSum)).sum,(amounts.map (·.stillUnpaid)).sum⟩
def overlappingYearPenalty (q : PaymentPenaltyYear) : Option Nat := do
  let f := q.imposedFilingPenalty.filter (fun p => p.account.taxYear == q.taxYear)
  let d := q.demandPenalties.filter (fun x => x.demand.taxYear == q.taxYear)
  guard (f.all (fun x => x.account.asOf.stamp ≤ q.asOf.stamp) &&
    d.all (fun x => x.asOf.valid && x.asOf.stamp ≤ q.asOf.stamp))
  let files ← f.toList.mapM filePenaltyAmount
  let demands ← d.mapM demandFiledCharge
  return files.sum + demands.sum
def upfrontCents (x : PaymentSurcharge) := (x.original+10)/20
def grossYearPenalty (x : PaymentSurcharge) :=
  (min (50*x.original) (10*x.original + x.monthlyBasesSum) + 100)/200
def coordinatedStatePenalty (q : PaymentPenaltyYear) : Option Nat := do
  let basis ← delayedYearBasis q
  let already ← overlappingYearPenalty q
  return Additions.caAdditional (grossYearPenalty basis) already 0
theorem delinquency_year_limit (q : PaymentSurcharge) (imposed : Nat) :
    Additions.caAdditional (grossYearPenalty q) imposed 0 ≤ (q.original+2)/4 := by
  unfold Additions.caAdditional grossYearPenalty
  omega
def latePaymentRows (src : String) (q : PaymentPenaltyYear) : Plan Effect :=
  let basis := delayedYearBasis q
  let b := basis.getD ⟨0,0,0⟩
  let amount := coordinatedStatePenalty q
  let already := overlappingYearPenalty q
  let has := basis.isSome && b.original > 0
  let applies (test : LatePaymentDuty → Bool) := has &&
    q.items.any (fun i => test i.duty && (lateChargeBasis i).any (·.original > 0))
  let monthly := grossYearPenalty b - upfrontCents b
  let unsure := q.items.any (fun i => paidNinetyPercent i && !paymentCauseExcused i &&
    (lateChargeBasis i).any (·.original > 0))
  ⟨src,[
    [clause amount.isSome False (.cents (amount.getD 0)),
     clause amount.isNone False (.review "Verify effective dates, allocations, notices and actual imposition of filing penalties."),
     clause (q.items.any paymentCauseExcused) False (.instruction "Remove defaults excused by reasonable cause without willful neglect."),
     clause unsure False (.review "Check the reasonable-cause presumption. The 90% test is met but additional FTB MAP 11.11 facts remain material.")],
    directRow (applies (· == .shown)) "Tax shown remains unpaid after the payment deadline including payment extensions.",
    directRow (applies (fun k => match k with | .omittedOr19051 _ => true | _ => false))
      "Unshown tax or a §19051 assessment remains unpaid after the 15-day demand period.",
    directRow (applies (· == .bank19021)) "The §19021 required payment was missed.",
    directRow (applies (· == .llc17941Or23091)) "The §17941 or §23091 required payment was missed.",
    directRow (applies (· == .partnership17948Or23097)) "The §17948 or §23097 required payment was missed.",
    [clause has False (.cents (grossYearPenalty b))],
    [clause has False (.cents (upfrontCents b))],
    [clause has False (.cents monthly)],
    directRow has "Cap at 25% and pay on demand. Count checks and money orders only when honored on presentment.",
    [clause (has && already.isSome) False (.cents (already.getD 0)),
     clause (has && amount.isSome) False (.instruction "Assess only the excess over same-year §19131 and §19133 failure-to-file penalties.")],
    [clause has False (.cents b.original)],
    directRow has "Subtract timely settled payments.",
    directRow has "Subtract tax credits claimable on the return.",
    [clause has False (.cents b.stillUnpaid)],
    directRow (q.items.any (fun i => i.account.requiredTaxCents < i.account.shownTaxCents))
      "Use the smaller required tax in place of tax shown.",
    [clause (has && monthly > 0) False (.instruction "No interest on the monthly portion."),
     clause (has && monthly > 0 && already.any (· > 0) && amount.any (· > 0)) False
       (.review "Identify the monthly portion of the residual coordinated penalty before computing interest.")],
    directRow (q.penaltyNoticeIssued.any (fun d => d.valid && d.year ≥ 1998))
      "Apply the amendments to notices issued beginning January 1, 1998."]⟩

def decliningBalance : UnpaidTaxCharge :=
  let t := {smallIncomeFailure.account with
    actualFiled := some ⟨2025,7,1⟩,requiredTaxCents := 80000,shownTaxCents := 90000,
    payments := [.checkOrOrder ⟨2025,4,15⟩ 80000 false,.paid ⟨2025,5,15⟩ 30000,
                 .paid ⟨2025,6,15⟩ 50000]}
  ⟨.shown,t,true,none,false,false,0,none⟩
def timelyWhenExtended : PaymentPenaltyYear :=
  ⟨2024,decliningBalance.account.asOf,none,[decliningBalance],none,[]⟩
theorem installments_and_annual_coordination :
    let q := timelyWhenExtended
    let prior := {repeatedNonfiling with demand := {repeatedNonfiling.demand with taxYear := 2023}}
    lateChargeBasis decliningBalance = some ⟨80000,130000,0⟩ ∧
    coordinatedStatePenalty q = some 4650 ∧
    coordinatedStatePenalty {q with imposedFilingPenalty := some smallIncomeFailure} = some 0 ∧
    coordinatedStatePenalty {q with demandPenalties := [prior]} = some 4650 :=
    by decide +kernel
theorem minimum_franchise_and_ninety_percent :
    let t := {decliningBalance.account with
      taxpayer := .corporation, shownTaxCents := 80000,payments := [.paid ⟨2025,4,15⟩ 72000]}
    let q := {decliningBalance with account := t}
    presumedLatePayCause q ∧
    !presumedLatePayCause {q with applicableCorporateMinimumCents := 80000} ∧
    !presumedLatePayCause {q with account := {t with payments := [.paid ⟨2025,4,15⟩ 71999]}} :=
    by decide +kernel
end TaxLaw.StateProcedureLaw
