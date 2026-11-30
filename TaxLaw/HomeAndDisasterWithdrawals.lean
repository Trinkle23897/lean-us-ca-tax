import TaxLaw.QualifiedEarlyPlanReceipts

namespace TaxLaw.CorporateEarningsLaw
open Lean (FromJson ToJson)
open California ReceiptsLaw

structure UncompletedHomePurchase where
  otherwiseQualified : Bool
  preventedByDisasterInArea : Option (RecoveryFacts × Date)
  delayedOrCancelled : Bool
  eligibleBeneficiaryAndRollover : Bool
  redepositToIRA : Bool
  redeposit : Date
  previousRedeposits : Nat
  returned : Nat
  deriving Repr, ToJson, FromJson

def homeCostUsed (w : Early.Withdrawal) :=
  match w.exception with
  | .firstHome _ _ _ n => n
  | _ => 0

def disasterHomeRedeposit (paid : Date) (p : UncompletedHomePurchase) :=
  p.preventedByDisasterInArea.any fun (d,last) =>
    majorDisaster72 d && last.valid && d.firstIncident.stamp ≤ last.stamp &&
      d.firstIncident.stamp ≤ (Statute.plusDays 180 paid).stamp &&
      paid.stamp ≤ (Statute.plusDays 30 last).stamp &&
      d.firstIncident.stamp ≤ p.redeposit.stamp && p.redeposit.stamp ≤ (finalDay180 d).stamp

def returnedHomePayment (w : Early.Withdrawal) (p : UncompletedHomePurchase) : Option Nat := do
  guard (screened w && w.account != .employeePlan && p.otherwiseQualified && p.eligibleBeneficiaryAndRollover &&
    p.redeposit.valid && w.paid.stamp ≤ p.redeposit.stamp &&
    p.returned+p.previousRedeposits ≤ min w.included (10000-homeCostUsed w))
  guard ((p.delayedOrCancelled && p.redepositToIRA && p.redeposit.stamp ≤ (Statute.plusDays 120 w.paid).stamp) ||
    disasterHomeRedeposit w.paid p)
  return p.returned

def changedOrRepayableRows (q : EarlyPlanReceipt) (home : Option UncompletedHomePurchase) : List Finding :=
  let w := q.payment
  let r := earlyReasonIndex q
  let reason := fun (code : Nat) => instructionIf (r == code)
  let simple := Early.firstTwo w && !q.firstTwoYearsQualifiedReplacementRollover
  let s := q.change.getD (continuingSeries w.paid)
  let prior := q.change.isSome && s.benefitedFromSeriesException
  let changed := prior && prematurelyModified true s
  let preserved := prior && seriesProtected s
  let used := homeCostUsed w
  let refund := home.bind (returnedHomePayment w)
  let cancelled := home.any (fun p => p.delayedOrCancelled && p.redepositToIRA &&
    p.redeposit.stamp ≤ (Statute.plusDays 120 w.paid).stamp)
  let fire := home.any (disasterHomeRedeposit w.paid)
  [instructionIf changed "Recapture tax if the equal periodic series changes prematurely.",
   instructionIf prior "Prior payment benefited from section 72(t)(2)(A)(iv).",
   instructionIf prior "Ignore death, disability and public safety paragraph (10) payments.",
   dateIf prior (ISO.afterMonths s.first 60),
   dateIf prior (ISO.afterMonths s.born 714),
   centsIf changed (recaptureSepp true s),
   countIf changed s.changed.year ++ instructionIf changed "Include interest from the otherwise taxable year through the first modification year.",
   instructionIf preserved "Preserve the equal payment exception.",
   instructionIf prior "Require qualified retirement payments.",
   instructionIf (prior && s.qualifiedExchangeOrRollover) "Include whole or partial transfers or rollovers to another qualified plan.",
   instructionIf preserved "Require unchanged compliance on combined payments.",
   instructionIf preserved "Use the combined stream and disregard this transfer as a modification.",
   instructionIf true "Include participants and IRA owners as employees.",
   instructionIf false "Repealed.",
   ratioIf simple 25 100,
   instructionIf q.firstTwoYearsQualifiedReplacementRollover "Do not increase the rate for a qualifying rollover after SIMPLE termination to the employer's replacement 401(k) or 403(b) with required withdrawal restrictions.",
   reason 292 "Apply the education exception to eligible IRA withdrawals.",
   reason 292 "Use qualified section 529(e)(3) expenses for the listed students.",
   reason 292 "Include the taxpayer.",
   reason 292 "Include the spouse.",
   reason 292 "Include a section 152(f)(1) child or a grandchild of either spouse.",
   reason 292 "Require a section 529(e)(5) eligible institution.",
   reason 292 "Reduce costs for section 25A(g)(2) assistance.",
   reason 293 "Check IRA proceeds used by a first-time buyer.",
   dateIf (r == 293) (Statute.plusDays 120 w.paid) ++ reason 293 "Pay expenses for self, spouse, or a child, grandchild or ancestor of either spouse.",
   amountIf (r == 293) (10000-used),
   reason 293 "Use the $10,000 lifetime ceiling.",
   amountIf (r == 293) used,
   reason 293 "Include acquisition, construction, reconstruction and customary settlement, financing and closing costs.",
   reason 293 "Apply the principal-home and first-time tests.",
   reason 293 "Test ownership of the individual and spouse.",
   reason 293 "Require two years up to acquisition without a present ownership interest in a principal home.",
   reason 293 "Exclude buyers under the historic section 1034(h) or (k) suspension the day before application.",
   reason 293 "Use the section 121 meaning of principal residence.",
   reason 293 "Determine acquisition by the applicable event.",
   reason 293 "Use the binding purchase contract date.",
   reason 293 "Use the start of construction or reconstruction.",
   optionalAmount (if cancelled then refund else none) ++ instructionIf cancelled "Allow a 120-day IRA redeposit if delay or cancellation alone prevented qualification.",
   instructionIf cancelled "Ignore the annual rollover limit for the redeposit.",
   instructionIf cancelled "Preserve the limit for other rollovers.",
   optionalAmount (if fire then refund else none) ++ instructionIf fire "Permit contributions up to the qualifying amount to an eligible beneficiary plan accepting rollover.",
   instructionIf fire "Deem a timely direct transfer under section 402 or 408.",
   instructionIf fire "Test a qualifying disaster-interrupted home purchase.",
   instructionIf fire "Require otherwise qualified first-home proceeds.",
   instructionIf fire "Require a disaster to prevent the intended purchase or construction in the affected area.",
   instructionIf fire "Count receipts from 180 days before the incident through 30 days after it ends.",
   instructionIf fire "Accept recontributions from the first incident day through 180 days after the applicable date.",
   optionalAmount q.transferredPortionOfGovernment457 ++ instructionIf q.transferredPortionOfGovernment457.isSome "Restrict this tax to qualified-plan money transferred into governmental 457(b).",
   reason 405 "After separation substitute the earlier of age fifty or twenty-five plan service years for public safety workers and covered private firefighters.",
   reason 405 "Require qualifying safety employment and the applicable plan.",
   reason 405 "Include state or local police, fire, medical response, corrections and specified forensic security workers.",
   reason 405 "Include designated federal police, customs, firefighter, air traffic, nuclear courier, Capitol Police, Supreme Court Police and State diplomatic security personnel."]

def planDisaster (q : EarlyPlanReceipt) : Option RecoveryFacts :=
  match q.special with
  | some (.disasterRecovery d) => some d
  | _ => none

def retirementDisasterRows (q : EarlyPlanReceipt) : List Finding :=
  let chosen := planDisaster q
  let d := chosen.getD (fire 0)
  let result := disaster d
  let exemption := result.map (·.reliefFromAdditionalTax)
  let relief := exemption.getD 0 > 0
  let safe := result.any (·.planSafeHarborForThisClaim)
  let plan := q.payment.account == .employeePlan
  let refund := earlyRefund72 q
  let current := (result.map (·.currentIncomeThirds)).getD 0
  let later := (result.map (·.eachOfNextTwoThirds)).getD 0
  whenPlanApplies chosen.isSome
  [instructionIf true "Apply recovery-distribution limits separately for each disaster.",
   optionalAmount exemption,
   dateIf true (finalDay180 d) ++ instructionIf true "Include the first incident day but exclude the last date shown.",
   instructionIf (d.homeInAreaDuringFEMAIncident && d.economicLoss) "Require principal abode in the area during the incident and economic loss.",
   amountIf true (22000-d.earlierSameDisaster),
   instructionIf safe "Protect plan compliance within the $22,000 employer-group ceiling.",
   instructionIf true "Aggregate controlled employers under 414(b), (c), (m) and (o).",
   optionalAmount refund ++ dateIf relief (ISO.afterMonths d.paid 36),
   instructionIf (refund.isSome && plan) "Treat as eligible rollover and timely direct trustee transfer.",
   instructionIf (refund.isSome && !plan) "Treat as timely direct IRA transfer.",
   shareIf relief current 3 ++ shareIf relief later 3 ++ instructionIf relief "Spread taxable recovery over three years unless electing current inclusion.",
   instructionIf relief "Apply election rules similar to section 408A(d)(3)(E).",
   instructionIf (majorDisaster72 d) "Require Stafford Act section 401 major disaster declaration after December 27, 2020.",
   instructionIf true "Apply common definitions to recovery and interrupted home purchases.",
   instructionIf d.major401Stafford "Use the area included in the declared major disaster.",
   instructionIf (!d.notSolely2020section301) "Exclude areas qualified solely by 2020 section 301.",
   dateIf true d.firstIncident ++ instructionIf true "FEMA determines the incident period.",
   dateIf true (applicableDisasterDate d),
   dateIf true ⟨2022,12,29⟩,
   dateIf true d.firstIncident,
   dateIf true d.declaration,
   instructionIf d.eligible402c8B "Use the section 402(c)(8)(B) plan definition.",
   instructionIf relief "Disregard rollover eligibility for mandatory transfers, notices and withholding.",
   instructionIf relief "Treat authorized withdrawals as permitted distributions.",
   instructionIf relief "Satisfy specified 401(k), 403(b) and 457(d) restrictions.",
   instructionIf relief "Money purchase plans may treat authorized in-service withdrawals as satisfying section 401(a)."]

def recoveryAfterDisaster (days : Nat) : EarlyPlanReceipt :=
  let disaster := fire days
  {payment := ⟨.employeePlan,⟨1981,12,19⟩,disaster.paid,disaster.claimed,0,.ordinary⟩,
   special := some (.disasterRecovery disaster)}

def redepositAfterDisaster (days : Nat) :=
  let d := fire 1
  let w : Early.Withdrawal := ⟨.ira,⟨1986,1,6⟩,d.paid,9000,0,.firstHome true d.paid 0 1000⟩
  let purchase : UncompletedHomePurchase :=
    ⟨true,some (d,⟨2025,1,31⟩),false,true,false,(fire days).paid,2000,7000⟩
  returnedHomePayment w purchase

set_option maxRecDepth 200000 in
theorem interrupted_home_allows_day_180_repayment :
    redepositAfterDisaster 180 = some 7000 ∧ redepositAfterDisaster 181 = none := by decide +kernel
end TaxLaw.CorporateEarningsLaw
