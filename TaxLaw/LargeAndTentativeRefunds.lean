import TaxLaw.ErrantRefund
import TaxLaw.RefundProtection
import TaxLaw.TaxProcedureDecisions
namespace TaxLaw.ReturnsAndCollectionLaw
open Lean
open ReleaseRefund Procedure Merchants
deriving instance FromJson, ToJson for ReviewForm
deriving instance Repr, FromJson, ToJson for Carryback

structure LargeClaim where
  listedTaxOr6411 : Bool
  cCorporation : Bool
  amountCents : Nat
  -- In the disaster case only the §165(i) portion released early is in scope.
  form : ReviewForm
  subsequentAndConnectedDeficiencyCents : Nat
  completeReportSent : Option Date
  creditOrRefund : Date
  deriving Repr, FromJson, ToJson

def anyDollar (cents : Nat) := (cents+99)/100

theorem threshold_in_cents (c d : Nat) :
    anyDollar c > d ↔ c > 100*d := by unfold anyDollar; omega

/-- Only the gross and net amounts are compared to whole-dollar
    thresholds. Rounding the deficiency by itself would be unsound. -/
def convertReview (q : LargeClaim) : Congressional :=
  let total := anyDollar q.amountCents
  let net := anyDollar (q.amountCents-q.subsequentAndConnectedDeficiencyCents)
  ⟨q.listedTaxOr6411,q.cCorporation,total,q.form,total-net,q.completeReportSent,q.creditOrRefund⟩

theorem actual_net_above (q : LargeClaim) (threshold : Nat) :
    let x := convertReview q
    x.refund-x.subsequentOrConnectedDeficiency>threshold ↔
    q.amountCents-q.subsequentAndConnectedDeficiencyCents>100*threshold := by
  unfold convertReview anyDollar
  dsimp
  omega

inductive CommitteeOrder where
  | noReportHere
  | waitForReportAndThirtyDays
  | waitingPeriodMet
  | reportAfterUponDetermination
  deriving Repr, DecidableEq, ToJson

def scheduleRefund (k : String) (q : LargeClaim) : Option (Resolution CommitteeOrder) := do
  guard (k=="US:6405" && q.creditOrRefund.valid &&
    !q.completeReportSent.any (fun d => !d.valid))
  let (before,after,enough) := committeeReview (convertReview q)
  return ⟨before || after, after, .noReportHere,
    if enough then .waitingPeriodMet else .waitForReportAndThirtyDays, .reportAfterUponDetermination⟩

def corpRefund (form : ReviewForm) (deficiency : Nat) : LargeClaim :=
  ⟨true,true,500000002,form,deficiency,some ⟨2026,5,1⟩,⟨2026,5,31⟩⟩

theorem before_or_after_by_one_cent :
    resolve (scheduleRefund "US:6405") (corpRefund .ordinary 2)=some .waitForReportAndThirtyDays ∧
    resolve (scheduleRefund "US:6405") {corpRefund .ordinary 2 with creditOrRefund:=⟨2026,6,1⟩}=
      some .waitingPeriodMet ∧
    resolve (scheduleRefund "US:6405") (corpRefund .tentative6411 2)=some .noReportHere ∧
    resolve (scheduleRefund "US:6405") (corpRefund .tentative6411 1)=some .reportAfterUponDetermination ∧
    resolve (scheduleRefund "US:6405") (corpRefund .disaster165iPaidEarly 2)=
      some .reportAfterUponDetermination := by decide +kernel

structure Adjustment where
  application : Carryback
  unconsolidatedOrdinaryTiming : Bool
  determinedDecreaseCents : Nat
  unpaidAffectedTaxIncluding6164 : Nat
  unsatisfiedPrior6164AfterFirstStep : Nat
  deriving Repr, ToJson, FromJson

structure Distribution6411 where
  againstDecreasedTax : Nat
  priorUnpaid6164 : Nat
  otherDueOrRefund : Nat
  deriving Repr, ToJson, DecidableEq

def disburse6411 (q : Adjustment) : Distribution6411 :=
  let v := FilingCredit.distribute q.determinedDecreaseCents q.unpaidAffectedTaxIncluding6164
    q.unsatisfiedPrior6164AfterFirstStep
  ⟨v.usedForNetTax,v.otherOffset,v.refundFromTaxReliefAndRefundAccount⟩

theorem decreased_tax_priority (q : Adjustment) :
  let r := disburse6411 q
  r.againstDecreasedTax+r.priorUnpaid6164+r.otherDueOrRefund=q.determinedDecreaseCents ∧
    (r.otherDueOrRefund>0 → r.againstDecreasedTax=q.unpaidAffectedTaxIncluding6164 ∧
      r.priorUnpaid6164=q.unsatisfiedPrior6164AfterFirstStep) := by
  dsimp [disburse6411,FilingCredit.distribute]
  omega

inductive AdjustmentOrder where
  | noTimelyGeneralApplication
  | limitedExaminationBy (day : Date) (mayDisallow : Bool)
      (distributionIfAllowed : Distribution6411)
  deriving Repr, ToJson, DecidableEq

/-- Here the last field of the shared allocation is the §6411 remainder
    to credit against an amount then due or refund by the examination
    deadline. Filing this application alone does not perfect a claim,
    subject to §6611(f)(4)(B). -/
def carryProcedure (k : String) (q : Adjustment) : Option (Resolution AdjustmentOrder) := do
  let c := q.application
  guard (k=="US:6411" && q.unconsolidatedOrdinaryTiming &&
    [c.lossYearClose,c.returnFiled,c.extendedReturnDue,c.filed].all (·.valid) &&
    c.lossYearClose.stamp<c.returnFiled.stamp && c.lossYearClose.stamp<c.extendedReturnDue.stamp)
  let last := days 90 (Remedy.laterDate c.filed (monthEndAfter c.extendedReturnDue 0))
  let part := disburse6411 q
  return ⟨timelyTentative c,c.materialOmissionOrErrorNotCorrectable,.noTimelyGeneralApplication,
    .limitedExaminationBy last false part,.limitedExaminationBy last true part⟩

def yrEndCarry (day : Date) : Adjustment :=
  ⟨⟨true,⟨2025,12,31⟩,⟨2026,6,1⟩,⟨2026,10,15⟩,day,false⟩,true,9500,1800,4600⟩

theorem twelve_month_carryback_window :
  resolve (carryProcedure "US:6411") (yrEndCarry ⟨2026,12,31⟩)=
    some (.limitedExaminationBy ⟨2027,3,31⟩ false ⟨1800,4600,3100⟩) ∧
  resolve (carryProcedure "US:6411") (yrEndCarry ⟨2027,1,1⟩)=some .noTimelyGeneralApplication :=
  by decide +kernel

theorem committee_timing (k : String) (x : LargeClaim) (v : CommitteeOrder) :
    resolve (scheduleRefund k) x=some v ↔ permits (scheduleRefund k) x v :=
  prescribed_effect (scheduleRefund k) x v

theorem examination_by_date (k : String) (x : Adjustment) (v : AdjustmentOrder) :
    resolve (carryProcedure k) x=some v ↔ permits (carryProcedure k) x v :=
  prescribed_effect (carryProcedure k) x v
end TaxLaw.ReturnsAndCollectionLaw
