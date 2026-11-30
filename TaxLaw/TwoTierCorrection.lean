import TaxLaw.EndowmentTax
import TaxLaw.MarketEntries

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw California
open ReturnsAndCollectionLaw (Resolution resolve permits prescribed_effect)
open CharityDuty (Event Taxable Process Remedy Charges)

structure CorrectionDocket where
  /-- Elapsed days from the deemed event date. -/
  asOf : Nat
  secondAssessment : Option Nat := none
  firstPaidInFull : Option Nat := none
  refundClaim : Option Nat := none
  denied : Option Nat := none
  suitBegan : Option Nat := none
  resolvedFinallyIncludingSupplement : Option Nat := none
  finalSecondTierJudgment : Bool := false
  secondCollectionJeopardized : Bool := false
  deriving Repr, ToJson, FromJson

def collectionStayed (s : CorrectionDocket) :=
  s.secondAssessment.any (fun n => n≤s.asOf &&
    s.firstPaidInFull.any (fun t => t≤min s.asOf (n+90)) &&
    s.refundClaim.any (fun t => t≤min s.asOf (n+90))) &&
  s.denied.all (fun d => s.asOf≤d+90 || s.suitBegan.any (fun t => t≤d+90)) &&
  s.resolvedFinallyIncludingSupplement.all (fun d => d>s.asOf) &&
  !s.secondCollectionJeopardized

structure ExemptRemedy where
  transaction : Taxable
  deemedEventDate : Date
  unresolvedBalanceAfterAttempt : Nat := 0
  removedFromJeopardy : Bool := false
  prohibitedAssessment6213Days : Nat
  docket : CorrectionDocket
  deriving Repr, ToJson, FromJson

def ExemptRemedy.corrected (x : ExemptRemedy) : Bool :=
  match x.transaction.event with
  | .undistributed | .excessBusiness => x.unresolvedBalanceAfterAttempt==0
  | .jeopardy => x.removedFromJeopardy
  | _ => true

def ExemptRemedy.effective (x : ExemptRemedy) : Taxable :=
  let q := x.transaction
  let success := q.remedy.completeLegalCorrectionAfter.filter (fun d => d≤x.docket.asOf && x.corrected)
  {q with remedy := {q.remedy with completeLegalCorrectionAfter := success}}

structure TierSettlement where
  initial : CharityDuty.Resolution
  additional : CharityDuty.Resolution
  windowEnds : Option Nat
  correctedInTime : Bool
  supplementalProceedingUntil : Option Nat
  collectionAndLimitationsSuspended : Bool
  chargesIfScheduled : Option Charges
  deriving Repr, DecidableEq, ToJson

def settleTiers (x : ExemptRemedy) : Option TierSettlement := do
  let s := x.docket
  let f := x.effective
  let e := f.event
  let r := f.remedy
  guard (x.deemedEventDate.valid && f.eventAndDistinctPeriodsEstablished &&
    r.extensionDays6213AndApproved≥x.prohibitedAssessment6213Days &&
    s.denied.all (fun d => s.refundClaim.any (·≤d)) &&
    s.refundClaim.all (fun d => s.firstPaidInFull.any (·≤d)))
  let first := CharityDuty.disposition (CharityDuty.dischargeFirst e r) f.status
  let second := CharityDuty.disposition (CharityDuty.dischargeSecond e r) f.status
  let last := CharityDuty.endDay r
  let extra := if s.finalSecondTierJudgment && CharityDuty.hasSecond e then last.map (·+90) else none
  let amounts := (CharityDuty.collect f).toOption
  guard ((CharityDuty.scale e).isNone || amounts.isSome)
  return ⟨first,second,last,CharityDuty.inWindow r,extra,
    CharityDuty.hasSecond e && collectionStayed s,amounts⟩

def tierResponse (x : CharityDuty.Resolution) : String :=
  match x with
  | .noReliefUnderRule => "Liability survives"
  | .noAssessment => "Withhold assessment"
  | .abate => "Abate assessed liability"
  | .creditOrRefund => "Credit or refund collected overpayment"

def secondTierRows (x : ExemptRemedy) : TradeRows :=
  let r := settleTiers x
  let applies := r.isSome && CharityDuty.hasSecond x.transaction.event
  let finalDay := r.bind (·.supplementalProceedingUntil)
  let stayed := r.any (·.collectionAndLimitationsSuspended)
  [[traceIf applies (tierResponse ((r.map (·.additional)).getD .noReliefUnderRule))],
   [countIf finalDay.isSome (finalDay.getD 0)],[traceIf stayed "Levy or court collection stayed"],
   [countIf (applies && x.docket.denied.isSome) (x.docket.denied.getD 0+90)],
   [traceIf stayed "Suspend 6502 limitation"],[traceIf (applies && x.docket.secondCollectionJeopardized) "Immediate collection"]]

def firstTierRows (x : ExemptRemedy) : TradeRows :=
  let r := settleTiers x
  let f := x.effective
  let relief := traceIf r.isSome (tierResponse ((r.map (·.initial)).getD .noReliefUnderRule))
  [[relief],[traceIf (f.event != .political && f.remedy.secretaryAcceptedNoWillfulNeglectAndReasonableCause) "Reasonable cause"],
   [traceIf (r.any (·.correctedInTime)) "Corrected in period"],[relief],
   [countIf (CharityDuty.qualifiedFirst f.event) (CharityDuty.sectionNo f.event)],
   [traceIf (f.event==.political && f.remedy.secretaryAcceptedNotWillfulAndFlagrant) "Political expenditure standard met"]]

def tierPeriodRows (x : ExemptRemedy) : TradeRows :=
  let z := settleTiers x
  let e := x.transaction.event
  let n := CharityDuty.sectionNo e
  let ordinary := e != .undistributed && e != .excessBusiness && e != .jeopardy
  let special := fun k => e==k && x.corrected && z.any (·.correctedInTime)
  let start := dateIf z.isSome x.deemedEventDate
  let correction := x.effective.remedy.completeLegalCorrectionAfter
  let endDay := z.bind (·.windowEnds)
  let whenFixed := countIf correction.isSome (correction.getD 0)
  [[countIf z.isSome n],[countIf (z.isSome && CharityDuty.hasSecond e) n],[start],
   [whenFixed],[countIf (ordinary && correction.isSome) (correction.getD 0)],[whenFixed],
   [valueIf (special .undistributed) 0],[countIf (special .excessBusiness) 0],
   [traceIf (special .jeopardy) "Removed from jeopardy"],[start],[countIf endDay.isSome (endDay.getD 0)],
   [countIf endDay.isSome x.prohibitedAssessment6213Days],
   [countIf endDay.isSome (x.transaction.remedy.extensionDays6213AndApproved-x.prohibitedAssessment6213Days)],
   [start],[dateIf (e==.undistributed) x.deemedEventDate],[dateIf (e==.excessBusiness) x.deemedEventDate],
   [dateIf (e==.fundingPlan) x.deemedEventDate],
   [dateIf (e != .undistributed && e != .excessBusiness && e != .fundingPlan) x.deemedEventDate]]

def courtCase : ExemptRemedy := {
  transaction := CharityDuty.fixed .selfDeal 205,deemedEventDate := ⟨2025,1,15⟩,prohibitedAssessment6213Days := 90,
  docket := {asOf := 245,secondAssessment := some 121,firstPaidInFull := some 130,refundClaim := some 142,denied := some 155}}

theorem correctable_self_deal_second_tier_only :
    (settleTiers courtCase).map (fun b => (b.initial,b.additional)) =
      some (.noReliefUnderRule,.abate) := by decide +kernel

theorem collection_deferral_last_day :
    collectionStayed courtCase.docket && !collectionStayed {courtCase.docket with asOf := 246} := by decide +kernel

def tierSettlementRule (k : String) (x : ExemptRemedy) : Option (Resolution TierSettlement) := do
  guard (["US:4961","US:4962","US:4963"].contains k)
  let r ← settleTiers x
  return .onlyWhen true r r

theorem tierSettlement_exact (k : String) (x : ExemptRemedy) (r : TierSettlement) :
    resolve (tierSettlementRule k) x = some r ↔ permits (tierSettlementRule k) x r :=
  prescribed_effect _ _ _

inductive ReliefTiers where
  | second (facts : ExemptRemedy)
  | first (facts : ExemptRemedy)
  | definition (facts : ExemptRemedy)
  deriving Repr, ToJson, FromJson

def charityReliefPlan : ReliefTiers → Plan TradeEffect
  | .second x => ⟨"US:4961",secondTierRows x⟩
  | .first x => ⟨"US:4962",firstTierRows x⟩
  | .definition x => ⟨"US:4963",tierPeriodRows x⟩

abbrev charityReliefRule := readPlan charityReliefPlan
theorem charityRelief_cases (k : String) (x : ReliefTiers) (v : Judgments TradeEffect) :
    resolve (charityReliefRule k) x = some v ↔ permits (charityReliefRule k) x v :=
  prescribed_effect _ _ _

end TaxLaw.BusinessCreditsLaw
