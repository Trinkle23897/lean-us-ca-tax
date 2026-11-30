import TaxLaw.MarketEntries
import TaxLaw.ReciprocalCredit
import TaxLaw.TaxRuling
import TaxLaw.RedemptionPlan
import TaxLaw.ErrantRefund

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (Resolution resolve permits prescribed_effect)

open California (Date)
open California.Statute (plusDays)
open Procedure (months)
inductive OffsetDebtKind where
  | federal | oasdi | income | unemploymentError | unemploymentContribution
  deriving Repr, DecidableEq, ToJson, FromJson

inductive AbateReason where
  | none | excessive | lateAssessment | unlawful | uncollectible | officialMath | agencyDeficiency | agencyPayment | mistakenRefund | badAdvice
  deriving Repr, DecidableEq, ToJson, FromJson

inductive SuspensionProblem where
  | none | filingPenalty | fraud | shown | grossError | reportable | criminal
  deriving Repr, DecidableEq, ToJson, FromJson

inductive TentativeKind where
  | loss | capital | priorCredit | claimOfRight
  deriving Repr, DecidableEq, ToJson, FromJson

structure OffsetDebt where
  kind : OffsetDebtKind
  accrued : Date
  principal : Nat
  permittedAdditions : Nat := 0
  oasdiProcess : Bool := false
  noticeAndOtherRequirements : Bool := false
  finalEnforceable : Bool := false
  daysOffered : Nat := 0
  fraudOrMissedEarnings : Bool := false
  deriving Repr,ToJson,FromJson
def isFederalOffset (d : OffsetDebt) :=
  d.kind == .federal || d.kind == .oasdi
def eligibleOffset (d : OffsetDebt) : Bool :=
  d.accrued.valid && d.noticeAndOtherRequirements && d.finalEnforceable && match d.kind with
  | .federal => true
  | .oasdi => d.oasdiProcess
  | .income => false
  | .unemploymentError => d.daysOffered ≥ 60 && d.fraudOrMissedEarnings
  | .unemploymentContribution => d.daysOffered ≥ 60
structure RefundLedger where
  federal : Nat
  california : Nat
  owing : ReleaseRefund.Owing
  caDebtAccrued : Date
  federalDebtAccrued : Date
  additionalDebts : List OffsetDebt
  yearEnd : Date
  refundable24or32 : Bool := false
  joint : Bool := false
  nondebtorShareEstablishedOASDI : Nat := 0
  improperOffset : Bool := false
  stateLocalTax : Bool := false
  disallowed : Bool := false
  insolventAffiliate : Bool := false
  bankError : Bool := false
  deriving Repr,ToJson,FromJson
structure WithheldPart where
  kind : OffsetDebtKind
  accrued : Date
  amount : Nat
  deriving Repr,DecidableEq,ToJson
def sortKeyDebt (d : OffsetDebt) : Nat × Nat :=
  (if isFederalOffset d then 0 else 1,d.accrued.stamp)
def insertAccruedDebt (d : OffsetDebt) : List OffsetDebt → List OffsetDebt
  | [] => [d]
  | h::t =>
    let a := sortKeyDebt d
    let b := sortKeyDebt h
    if a.1 < b.1 || (a.1 == b.1 && a.2 ≤ b.2) then d::h::t else h::insertAccruedDebt d t
def debtOffsets (available : Nat) : List OffsetDebt → Nat × List WithheldPart
  | [] => (available,[])
  | d::t =>
    let paid := min available (d.principal+d.permittedAdditions)
    let r := debtOffsets (available-paid) t
    (r.1,⟨d.kind,d.accrued,paid⟩::r.2)
def offsetTotal (payments : List WithheldPart) (k : OffsetDebtKind) :=
  ((payments.filter fun p => p.kind == k).map (·.amount)).sum
structure RefundOrderResult where
  split : ReleaseRefund.Split
  unemployment : Nat
  injuryPaidSeparately : Nat
  grossOffsets : List WithheldPart
  holdUntil : Option Date
  deriving Repr,DecidableEq,ToJson
def creditsAgainstRefund (x : RefundLedger) : RefundOrderResult :=
  let initial := ReleaseRefund.stateFirst x.federal x.california x.owing
  let remainingCA := x.owing.oldCAIncomeTax-initial.stateCreditOld
  let income : OffsetDebt := {
    kind := .income,accrued := x.caDebtAccrued,
    principal := if ReleaseRefund.qualifies x.owing.certificationOfRemainder then remainingCA else 0}
  let fed : OffsetDebt := {kind := .federal,accrued := x.federalDebtAccrued, principal := x.owing.notifiedOtherFederalDebt}
  let debts := fed :: income :: x.additionalDebts.filter eligibleOffset
  let available := x.federal-initial.usIncomeTaxCreditOld-initial.support
  let (left,posted) := debtOffsets available (debts.foldr insertAccruedDebt [])
  let total := offsetTotal posted
  let restored := if x.joint then min x.nondebtorShareEstablishedOASDI (total .oasdi) else 0
  let next := min left x.owing.electedNextUS
  let ca := total .income
  let split := {initial with
    agency := total .federal + total .oasdi-restored
    topToCalifornia := ca
    oldStateTaxRemaining := remainingCA-ca
    usNextYear := next
    usCash := left-next}
  ⟨split,total .unemploymentError+total .unemploymentContribution,restored,posted,
     if x.refundable24or32 then some (months {x.yearEnd with day := 15} 2) else none⟩
def offsetExample : RefundLedger :=
  {federal := 4500,california := 600,
   owing := ⟨500,1000,300,3000,true,⟨.judgmentOrPostHearing true,true,true,60,true,true⟩,200,0⟩,
   caDebtAccrued := ⟨2021,1,1⟩,federalDebtAccrued := ⟨2024,1,1⟩, yearEnd := ⟨2025,12,31⟩,
   refundable24or32 := true,
   additionalDebts := [{
     kind := .unemploymentContribution,accrued := ⟨2020,1,1⟩,principal := 800,
     noticeAndOtherRequirements := true,finalEnforceable := true,daysOffered := 60}]}

structure AbatementFile where
  issue : AbateReason
  filed : Date
  due : Date
  unpaid : Nat := 0
  affected : Nat := 0
  subtitleAB : Bool := true
  demand : Option Date := none
  attributable : Bool := false
  contactedInWriting : Bool := false
  refundAmount : Nat := 0
  advice : TraderRights.Ruling := TraderRights.statement .officialIRS
  timelyIndividualA : Bool := false
  exclusions : SuspensionProblem := .none
  signedAddition : Option Date := none
  liabilityNotice : Option Date := none
  closed : List Date := []
  interestClaimFiled : Option Date := none
  refusalMailed : Option Date := none
  meetsSize : Bool := false
  deriving Repr,ToJson,FromJson
def abatableAmount (x : AbatementFile) : Nat :=
  match x.issue with
  | .excessive | .lateAssessment | .unlawful | .uncollectible => min x.unpaid x.affected
  | .officialMath => x.affected
  | .agencyDeficiency | .agencyPayment => if !x.attributable && x.contactedInWriting then x.affected else 0
  | _ => 0
def mandatoryInterest (x : AbatementFile) :=
  x.issue == .mistakenRefund && x.refundAmount ≤ 50000 && !x.attributable
def suspendStart (x : AbatementFile) : Option Date := do
  guard (x.timelyIndividualA && x.exclusions == .none)
  let first := Remedy.laterDate x.due (Remedy.laterDate x.filed (x.signedAddition.getD x.filed))
  let endNotice ← Returns.following (OwnerRedemption.dayBefore (months first 36)) x.closed
  guard (!x.liabilityNotice.any (fun d => d.stamp ≤ endNotice.stamp))
  some (plusDays 1 endNotice)
def suspendEnd (x : AbatementFile) : Option Date :=
  if (suspendStart x).isSome then x.liabilityNotice.map (plusDays 21) else none
def abatementReview (x : AbatementFile) : Option Date × Option Date :=
  if !x.meetsSize then (none,none) else
  let initial := x.interestClaimFiled.map (plusDays 180)
  let first := match initial,x.refusalMailed with
    | none,b => b
    | a,none => a
    | some a,some b => if a.stamp < b.stamp then some a else some b
  (first.map (plusDays 1),x.refusalMailed.bind (fun t => Returns.following (plusDays 180 t) x.closed))
def delayAbatement : AbatementFile :=
  {issue := .agencyDeficiency,filed := ⟨2026,3,7⟩,due := ⟨2026,4,15⟩,unpaid := 8200,affected := 430,
   contactedInWriting := true,timelyIndividualA := true,liabilityNotice := some ⟨2029,5,1⟩}

structure TentativeFile where
  kind : TentativeKind
  closed : Date
  due : Date
  filed : Date
  claimed : Date
  verified : Bool := false
  amount : Nat := 0
  determined : Nat := 0
  recomputed : Nat := 0
  unpaid : Nat := 0
  unsatisfied6164 : Nat := 0
  nowDue : Nat := 0
  consolidated : Bool := false
  approved : Bool := false
  omissions : Bool := false
  rightClaimCredit : Nat := 0
  rightClaimOverpayment : Nat := 0
  paidOn : Option Date := none
  deriving Repr,ToJson,FromJson
def tentativeTimely (x : TentativeFile) :=
  ReleaseRefund.timelyTentative ⟨x.verified && (!x.consolidated || x.approved),x.closed,x.filed,x.due,x.claimed,x.omissions⟩
def tentativeDue (x : TentativeFile) : Option Date := do
  guard (tentativeTimely x)
  let base ← if x.kind == .claimOfRight then x.paidOn else some (Procedure.monthEndAfter x.due 0)
  some (plusDays 90 (Remedy.laterDate x.claimed base))
def tentativeDecrease (x : TentativeFile) :=
  if (tentativeDue x).isNone || x.omissions then 0
  else if x.kind == .claimOfRight then x.rightClaimOverpayment else x.determined-x.recomputed
structure LargeRefund where
  cCorporation : Bool
  covered : Bool
  disasterEarly : Bool
  tentative : Bool
  amount : Nat
  deficiency : Nat
  reported : Option Date
  paid : Date
  deriving Repr,ToJson,FromJson
def reviewRefund (x : LargeRefund) :=
  ReleaseRefund.committeeReview ⟨x.covered,x.cCorporation,x.amount,
    if x.tentative then .tentative6411 else if x.disasterEarly then .disaster165iPaidEarly else .ordinary,
    x.deficiency,x.reported,x.paid⟩
def tentativeAdjustment : TentativeFile :=
  {kind := .loss,closed := ⟨2025,12,31⟩,due := ⟨2026,4,15⟩,filed := ⟨2026,3,1⟩,claimed := ⟨2026,3,15⟩,
   verified := true,amount := 200000,determined := 60000,recomputed := 18000,unpaid := 12000,unsatisfied6164 := 13000}
inductive AdministrativeRefund where
  | reductions (result : RefundOrderResult)
  | abate (claimBar : Bool) (upTo mandatory : Nat) (interestCutoff : Option Date)
      (advice : Option TraderRights.Reductions) (start finish petitionFrom petitionEnd : Option Date)
  | report (prior subsequent meetsDelay : Bool)
  | tentative (byDate : Option Date) (reduction sameUnpaid installment credit cash : Nat)
  deriving Repr,DecidableEq,ToJson
def interestAbateThrough (x : AbatementFile) :=
  if x.issue == .officialMath then x.demand.map (plusDays 30)
  else if mandatoryInterest x then x.demand else none

def refundAllocationValue (x : RefundLedger) : AdministrativeRefund :=
  .reductions (creditsAgainstRefund x)

def abatementPeriodsValue (x : AbatementFile) : AdministrativeRefund :=
  let d := abatementReview x
  .abate x.subtitleAB (abatableAmount x) (if mandatoryInterest x then x.affected else 0)
    (interestAbateThrough x) (if x.issue == .badAdvice then some (TraderRights.reductions x.advice) else none)
    (suspendStart x) (suspendEnd x) d.1 d.2

def committeeRefundValue (x : LargeRefund) : AdministrativeRefund :=
  let q := reviewRefund x
  .report q.1 q.2.1 q.2.2

def tentativeAmountsValue (x : TentativeFile) : AdministrativeRefund :=
  let d := tentativeDecrease x
  let a := min d x.unpaid
  let b := min (d-a) x.unsatisfied6164
  let c := min (d-a-b) x.nowDue
  .tentative (tentativeDue x) d a b c (d-a-b-c)

theorem order_by_accrual_within_state :
    (creditsAgainstRefund offsetExample).unemployment = 800 ∧
    (creditsAgainstRefund {offsetExample with caDebtAccrued := ⟨2019,1,1⟩}).unemployment = 300 ∧
    (creditsAgainstRefund offsetExample).holdUntil = some ⟨2026,2,15⟩ := by decide +kernel
theorem tentative_applied_first :
    tentativeAmountsValue tentativeAdjustment =
      .tentative (some ⟨2026,7,29⟩) 42000 12000 13000 0 17000 := by decide +kernel
theorem refund_offset_ledger_balances (n : Nat) (debts : List OffsetDebt) :
    let r := debtOffsets n debts
    r.1 + (r.2.map (·.amount)).sum = n := by
  induction debts generalizing n with
  | nil => simp [debtOffsets]
  | cons d ds ih =>
    have h := ih (n-min n (d.principal+d.permittedAdditions))
    simp only [debtOffsets,List.map_cons,List.sum_cons]
    dsimp at h
    omega
def refundAllocationRows (x : RefundLedger) : TradeRows :=
  let ok (b : Bool) := traceIf b "Applicable"
  let val (b : Bool) (n : Nat) := valueIf b n
  let day (t : Option California.Date) := dateIf t.isSome (t.getD ⟨2025,1,1⟩)
  let b := creditsAgainstRefund x
  let s := b.split
  let i := offsetTotal b.grossOffsets .oasdi
  let u := b.unemployment > 0
  let q := s.topToCalifornia > 0
  let c := x.owing.certificationOfRemainder

  List.flatten
    [[[val true s.usIncomeTaxCreditOld, val true s.usCash],
      [val true s.usNextYear],
      [val true s.support]],
     List.replicate 5 [val (s.agency > 0) s.agency],
     [[val (i > 0) i]],
     List.replicate 3 [ok (i > 0 && x.joint)],
     [[val (i > 0) b.injuryPaidSeparately],
      [val (i > 0) (i-b.injuryPaidSeparately)],
      [val (i > 0) i]],
     List.replicate 4 [val q s.topToCalifornia],
     [[ok (q && x.joint)],
      [ok c.caAddressOnThatFederalReturn],
      [val q s.topToCalifornia],
      [val q s.topToCalifornia],
      [val true s.usIncomeTaxCreditOld],
      [val true s.support],
      [val true s.agency],
      [val true s.usNextYear],
      [val q s.topToCalifornia],
      [ok c.proposedByCertifiedMailReturnReceipt],
      [ok c.proposedByCertifiedMailReturnReceipt],
      [countIf (c.daysToPresentEvidence ≥ 60) c.daysToPresentEvidence],
      [ok c.evidenceConsideredAndEnforceabilityFound],
      [ok c.otherConditionsIncludingAmountAndEffortsMetAndSecretaryNotified],
      [ok (ReleaseRefund.qualifyingDebt c.debt)]],
     List.replicate 4 [ok (match c.debt with | .judgmentOrPostHearing b => b | _ => false)],
     [[ok (match c.debt with | .uncollectedAssessment t y => t && y | _ => false)],
      [ok (q && x.stateLocalTax)],
      [ok q],
      [ok (q && x.improperOffset)]],
     List.replicate 4 [val u b.unemployment],
     [[ok (u && x.joint)],
      [val u b.unemployment],
      [val u b.unemployment],
      [val true s.usIncomeTaxCreditOld],
      [val true s.support],
      [val true s.agency],
      [val true s.usNextYear],
      [val u b.unemployment]],
     List.replicate 6 [ok u],
     [[val u (offsetTotal b.grossOffsets .unemploymentError)],
      [val u (offsetTotal b.grossOffsets .unemploymentContribution)],
      [ok (u && x.additionalDebts.any (fun d => !isFederalOffset d && eligibleOffset d && d.permittedAdditions > 0))]],
     List.replicate 3 [ok u],
     [[ok (u && x.improperOffset)],
      [checkIf (u || q || s.support+s.agency > 0) "Challenge underlying obligation with creditor"],
      [val (s.agency > 0) s.agency],
      [val true (s.support+s.topToCalifornia+b.unemployment)],
      [val (s.agency > 0) s.agency],
      [ok x.insolventAffiliate],
      [ok x.disallowed],
      [day b.holdUntil]],
     List.replicate 6 [traceIf x.bankError "Trace, recover and correct misdirected deposit"]]

def abatementPeriodsRows (x : AbatementFile) : TradeRows :=
  let ok (b : Bool) := traceIf b "Applicable"
  let val (b : Bool) (n : Nat) := valueIf b n
  let pay (b : Bool) (n : Nat) := ratioIf b n 100
  let day (t : Option California.Date) := dateIf t.isSome (t.getD ⟨2025,1,1⟩)
  let u := x.issue
  let q := u == .badAdvice && x.advice.author == .officialIRS
  let n := abatableAmount x
  let a := abatementReview x

  List.flatten
    [[[val (u == .excessive || u == .lateAssessment || u == .unlawful) n],
      [val (u == .excessive) n],
      [val (u == .lateAssessment) n],
      [val (u == .unlawful) n],
      [ok x.subtitleAB],
      [val (u == .uncollectible) n],
      [day (if u == .officialMath then interestAbateThrough x else none)],
      [val (u == .agencyDeficiency || u == .agencyPayment) n],
      [val (u == .agencyDeficiency) n],
      [val (u == .agencyPayment) n],
      [val (u == .agencyDeficiency || u == .agencyPayment) n],
      [val (mandatoryInterest x) x.affected],
      [ok (u == .mistakenRefund && x.attributable)],
      [val (u == .mistakenRefund && x.refundAmount > 50000) x.refundAmount],
      [pay q (TraderRights.reductions x.advice).mandatoryCents],
      [pay q (TraderRights.reductions x.advice).mandatoryCents],
      [ok (q && TraderRights.relies x.advice)],
      [ok (q && !x.advice.federalChargeResultsFromInsufficientOrInaccurateFacts)],
      [ok x.timelyIndividualA],
      [dateIf x.timelyIndividualA x.filed],
      [dateIf x.timelyIndividualA x.due],
      [day (suspendStart x)],
      [day (suspendStart x)],
      [day x.signedAddition],
      [ok (x.exclusions != .none)],
      [ok (x.exclusions == .filingPenalty)],
      [ok (x.exclusions == .fraud)],
      [ok (x.exclusions == .shown)],
      [ok (x.exclusions == .grossError)],
      [ok (x.exclusions == .reportable)],
      [ok (x.exclusions == .criminal)],
      [day (suspendStart x)],
      [day (suspendStart x)],
      [day (suspendEnd x)],
      [day a.1],
      [day a.1],
      [day x.refusalMailed],
      [day (x.interestClaimFiled.map (plusDays 180))],
      [day a.2]],
     List.replicate 3 [checkIf a.1.isSome "Tax Court review"],
     [[checkIf a.1.isSome "7508A"]]]

def committeeRefundRows (x : LargeRefund) : TradeRows :=
  let ok (b : Bool) := traceIf b "Applicable"
  let val (b : Bool) (n : Nat) := valueIf b n
  let q := reviewRefund x

  [[val q.1 x.amount, ok q.2.2],
   [val (q.2.1 && x.tentative) (x.amount-x.deficiency)],
   [val (q.2.1 && x.disasterEarly) x.amount]]

def tentativeAmountsRows (x : TentativeFile) : TradeRows :=
  let ok (b : Bool) := traceIf b "Applicable"
  let val (b : Bool) (n : Nat) := valueIf b n
  let day (t : Option California.Date) := dateIf t.isSome (t.getD ⟨2025,1,1⟩)
  let c := tentativeTimely x && x.kind == .claimOfRight
  let q := tentativeTimely x && x.kind != .claimOfRight
  let d := tentativeDecrease x

  List.flatten
    [[[ok q],
      [val q x.amount],
      [val q x.determined],
      [val q d],
      [val q x.unpaid],
      [val q x.unsatisfied6164],
      [ok q],
      [ok q],
      [day (if q then tentativeDue x else none), val q d],
      [ok (q && x.consolidated)],
      [ok c],
      [ok c],
      [dateIf c (months x.closed 12)],
      [ok c],
      [val c x.recomputed],
      [val c x.determined],
      [val c x.rightClaimCredit],
      [val c x.rightClaimOverpayment],
      [ok c],
      [day (if c then tentativeDue x else none)],
      [day (if c then tentativeDue x else none)]],
     List.replicate 3 [val c d],
     [[ok (c && x.consolidated)]]]

inductive RefundRoutingQuestion where
  | refundAllocation (facts : RefundLedger)
  | abatementPeriods (facts : AbatementFile)
  | committeeRefund (facts : LargeRefund)
  | tentativeAmounts (facts : TentativeFile)
  deriving Repr, ToJson, FromJson

def refundRoutingPlan : RefundRoutingQuestion → Plan TradeEffect
  | .refundAllocation x => ⟨"US:6402",refundAllocationRows x⟩
  | .abatementPeriods x => ⟨"US:6404",abatementPeriodsRows x⟩
  | .committeeRefund x => ⟨"US:6405",committeeRefundRows x⟩
  | .tentativeAmounts x => ⟨"US:6411",tentativeAmountsRows x⟩

abbrev refundRoutingRule := readPlan refundRoutingPlan
theorem refundRouting_cases (k : String) (x : RefundRoutingQuestion) (v : Judgments TradeEffect) :
    resolve (refundRoutingRule k) x = some v ↔ permits (refundRoutingRule k) x v :=
  prescribed_effect _ _ _

def refundRoutingAnswer (x : RefundRoutingQuestion) :=
  some (match x with
    | .refundAllocation q => refundAllocationValue q
    | .abatementPeriods q => abatementPeriodsValue q
    | .committeeRefund q => committeeRefundValue q
    | .tentativeAmounts q => tentativeAmountsValue q)

def refundRoutingCalcRule (k : String) (x : RefundRoutingQuestion) : Option (Resolution AdministrativeRefund) := do
  let ok : Bool := match x with
    | .refundAllocation _ => k == "US:6402"
    | .abatementPeriods _ => k == "US:6404"
    | .committeeRefund _ => k == "US:6405"
    | .tentativeAmounts _ => k == "US:6411"
  guard ok
  let r ← refundRoutingAnswer x
  return .onlyWhen true r r

theorem refundRoutingCalc_exact (k : String) (x : RefundRoutingQuestion) (r : AdministrativeRefund) :
    resolve (refundRoutingCalcRule k) x = some r ↔ permits (refundRoutingCalcRule k) x r :=
  prescribed_effect _ _ _

end TaxLaw.BusinessCreditsLaw
