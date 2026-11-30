import TaxLaw.RestoringSuspendedPensions
import TaxLaw.LimitsDuringUnderfunding

namespace TaxLaw.CorporateEarningsLaw
open Lean (FromJson ToJson)
open RetirementLaw

structure ValuationForRestrictions where
  assetValue : Nat
  balancesRemaining : Nat
  fundingTarget : Nat
  recentOrdinaryAnnuities : Nat
  qualifyingSecurity : Nat
  deriving Repr, ToJson, FromJson

def adjustedAttainment (v : ValuationForRestrictions) : Option Nat :=
  let b := if v.assetValue ≥ v.fundingTarget then 0 else v.balancesRemaining
  let assets := v.assetValue + v.qualifyingSecurity + v.recentOrdinaryAnnuities - b
  let target := v.fundingTarget+v.recentOrdinaryAnnuities
  if target == 0 then none else some (10000*assets/target)

/-- In the absence of timely certification §436(h)(2) supplies a bracket,
    not an asset valuation. Use the top of that bracket only in barrier tests. -/
inductive RestrictionLevel where
  | belowSixty | measured (bp : Nat)
  deriving DecidableEq

def boundForRestriction : RestrictionLevel → Nat
  | .belowSixty => 5999
  | .measured n => n

structure LimitCertificate where
  monthOfYear : Nat
  currentTimelyBP : Option Nat
  previous : Option Nat
  previousRestricted : Bool
  priorApplicableBarrier : Nat
  deriving Repr, ToJson, FromJson

def allowedMeasurement (x : LimitCertificate) : Option RestrictionLevel := do
  guard (1 ≤ x.monthOfYear && x.monthOfYear ≤ 12)
  if let some t := x.currentTimelyBP then return .measured t
  if x.monthOfYear ≥ 10 then return .belowSixty
  let p ← x.previous
  if x.previousRestricted then return .measured p
  guard ([6000,8000].contains x.priorApplicableBarrier && x.monthOfYear ≥ 4 &&
    x.priorApplicableBarrier ≤ p && p ≤ x.priorApplicableBarrier+1000)
  return .measured (p-1000)

structure RestrictionsOnBenefits where
  singleEmployerDBOtherThanCSEC : Bool
  current : ValuationForRestrictions
  certificate : LimitCertificate
  payment : RequestedPayment
  afterValuation : Bool
  amendment : ChangeInObligation
  event : ChangeInObligation
  collective : Bool
  deemedReductionNeeded : Nat
  affectsPaymentLimit : Bool
  wouldFullyLift : Bool
  deriving Repr, ToJson, FromJson

def requiredBalanceReduction (x : RestrictionsOnBenefits) :=
  if x.wouldFullyLift && (x.affectsPaymentLimit || x.collective) then x.deemedReductionNeeded else 0

def measuredRestrictions (x : RestrictionsOnBenefits) : Option (Nat × Bool × Nat × Nat) := do
  if !x.singleEmployerDBOtherThanCSEC then
    return (x.payment.singlePlan.unrestrictedPaymentCents,false,0,0)
  let bp := boundForRestriction (← allowedMeasurement x.certificate)
  let young := x.payment.firstFiveWithPredecessors
  let payment := underPaymentLimits {x.payment with
    singlePlan := {x.payment.singlePlan with adjustedFundingBP := if x.afterValuation then bp else 10000}}
  let req := fun (a : ChangeInObligation) (b : Bool) =>
    releaseContribution b {a with withinFirstFive := young, aftapBeforeBP := bp}
  return (payment.1,payment.2,req x.amendment true,req x.event false)

def fundingRestrictionRows (q : RestrictionsOnBenefits) : List Finding :=
  let x := q.payment
  let w := x.singlePlan
  let c := q.certificate
  let s := q.current
  let test := allowedMeasurement c
  let pct := test.map boundForRestriction
  let result := measuredRestrictions q
  let amendment := q.amendment
  let occasion := q.event
  let a := !x.firstFiveWithPredecessors && amendment.newOrIncreasedLiability
  let e := !x.firstFiveWithPredecessors && occasion.coveredUnpredictableEventOccurred
  let low := pct.any (· < 6000)
  let mid := pct.any (fun n => 6000 ≤ n && n < 8000)
  let pay := x.withinProhibitedDefinition && !x.immediateWithoutConsent411 && !w.continuouslyFrozenSince20050901
  let part := q.afterValuation && pay && mid
  let noCert := c.currentTimelyBP.isNone
  let timing := noCert && !c.previousRestricted && test.isSome && c.monthOfYear < 10
  let security := instructionIf (s.qualifyingSecurity > 0)
  let period := instructionIf true
  let blocked := result.any (fun r => r.2.1)
  whenPlanApplies q.singleEmployerDBOtherThanCSEC [reviewIf result.isNone "Verify certification, restrictions, cash cure amounts, balances and effective dates." ++ period "Restrict single-employer DB benefits for §401(a)(29).",
   optionalAmount ((result.map (fun r => r.2.2.2)).filter (fun _ => e)) ++ instructionIf (e && result.any (fun r => r.2.2.2 > 0)) "Contingent benefit prohibited.",
   instructionIf (e && low) "Pre-event level below 60%.",
   instructionIf (e && occasion.aftapAfterBP < 6000) "Event takes plan below 60%.",
   amountIf e occasion.extraPaid ++ instructionIf e "Cure effective first day of year.",
   amountIf (e && low) occasion.targetIncrease,
   amountIf (e && !low && occasion.aftapAfterBP < 6000) occasion.contributionToReachThreshold,
   instructionIf e "Benefit payable solely due to unpredictable event.",
   instructionIf e "Include shutdown and similar event.",
   instructionIf e "Exclude age, service, compensation, death and disability.",
   optionalAmount ((result.map (fun r => r.2.2.1)).filter (fun _ => a)) ++ instructionIf (a && result.any (fun r => r.2.2.1 > 0)) "Increased liability amendment blocked.",
   instructionIf (a && (low || mid)) "Pre-amendment funding below 80%.",
   instructionIf (a && amendment.aftapAfterBP < 8000) "Post-amendment funding below 80%.",
   amountIf a amendment.extraPaid ++ instructionIf a "Cure from later of year start or amendment effective date.",
   amountIf (a && (low || mid)) amendment.targetIncrease,
   amountIf (a && !low && !mid && amendment.aftapAfterBP < 8000) amendment.contributionToReachThreshold,
   instructionIf (a && amendment.nonCompensationFormulaWithinAverageWageGrowth) "Non-pay formula increase within contemporaneous average wage growth exempt.",
   centsIf (low && q.afterValuation && pay) 0,
   centsIf (pay && w.bankrupt && !w.specialCertification100) 0 ++ instructionIf w.bankrupt "Require 100% certified without segment stabilization.",
   centsIf (result.isSome && part) ((result.map Prod.fst).getD 0),
   centsIf part (w.unrestrictedPaymentCents/2),
   centsIf part w.guaranteePVCents,
   instructionIf (part && w.priorPaymentRestrictedPeriod) "Single restricted payment exhausted for consecutive restricted years.",
   instructionIf part "Treat beneficiary and alternate payee as same participant. Allocate like benefit unless order specifies otherwise.",
   instructionIf w.continuouslyFrozenSince20050901 "Frozen since September 1, 2005. Payment exemption.",
   instructionIf pay "Apply prohibited payment definition.",
   period "Include excess over single life plus qualifying supplements when annuity begins in restricted period.",
   period "Include irrevocable insurer commitment.",
   period "Include regulated payments.",
   instructionIf x.immediateWithoutConsent411 "§411 immediate distribution exception.",
   instructionIf blocked "Accruals cease as of valuation date.",
   instructionIf w.contributionRestoresAccrual "Cash above minimum restores 60% attainment and accruals from first day.",
   amountIf true s.qualifyingSecurity,
   security "Accept statutory collateral.",
   security "Approved corporate surety bond.",
   security "Escrow cash or Treasury obligations due within three years.",
   security "Other security satisfactory to all and Treasury.",
   security "Enforce after earliest trigger.",
   security "Plan termination.",
   security "Subsequent plan year missed required contribution due date.",
   security "Seventh successive below-60% year valuation.",
   security "Release in whole or part with interest as prescribed.",
   period "No balance credits for additional cash cures.",
   amountIf true (requiredBalanceReduction q) ++ period "Deem balance reduction needed to avoid limitation before additional cash.",
   instructionIf (!q.wouldFullyLift) "No mandatory reduction unable to remove limitation.",
   instructionIf (!q.collective) "Only payment limitation can compel balance reduction.",
   instructionIf x.firstFiveWithPredecessors "With predecessors first five years exempt contingent, amendment and accrual limits.",
   ratioIf (noCert && c.previousRestricted && c.monthOfYear < 10 && pct.isSome) (pct.getD 0) 10000,
   instructionIf (test == some .belowSixty) "No timely certificate. Conclusive below-60% from day one of tenth month, deemed valuation date.",
   instructionIf timing "Temporary reduced presumption.",
   ratioIf timing (c.previous.getD 0) 10000,
   instructionIf timing "No certificate on first day fourth month.",
   ratioIf timing (pct.getD 0) 10000 ++ instructionIf timing "Fourth month first day deemed valuation until certification.",
   period "End-of-limitation rules.",
   period "Unless plan varies, resume next day.",
   period "Plan controls handling of missed payments or accruals.",
   period "Measure attainment.",
   period "Start from §430(d)(2).",
   ratioIf (adjustedAttainment s).isSome ((adjustedAttainment s).getD 0) 10000 ++ amountIf true s.recentOrdinaryAnnuities,
   instructionIf (s.assetValue ≥ s.fundingTarget) "At gross 100% no balance reduction.",
   period "Treasury adjustments for non-opening valuation.",
   period "Single employer means nonmultiemployer."]

def lateActuary (month : Nat) : RestrictionsOnBenefits :=
  ⟨true,⟨880000,30000,1000000,0,0⟩,⟨month,none,some 8500,false,8000⟩,
    {paymentAt 8500 with firstFiveWithPredecessors := false},true,pensionIncrease 7400,
    {pensionIncrease 7400 with coveredUnpredictableEventOccurred := false},false,0,false,false⟩

theorem certification_changes_payout_and_accrual :
    measuredRestrictions (lateActuary 4) = some (17600000,false,9675,0) ∧
    measuredRestrictions (lateActuary 10) = some (0,true,9675,0) ∧
    adjustedAttainment ⟨10000,1000,10000,100,0⟩ = some 10000 := by decide +kernel
end TaxLaw.CorporateEarningsLaw
