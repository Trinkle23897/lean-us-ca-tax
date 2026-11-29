import TaxLaw.IncomeTaxAction
namespace TaxLaw.ReleaseRefund
open SourceReading Procedure Merchants Lean
structure Misdirected where
  deposited : Date
  otherAccount : Bool
  agencyError : Bool
  otherAgencyDeterminationOfError : Bool
  determinedDesignatedAndTaxpayerOrPreparerOrEROError : Bool
  determinedNoReceiptAndPayeeNotEntitled : Bool
  writtenAffidavitRequestSatisfiedOrNone : Bool
  lastNPAMail : Date
  compliantDemandMailed : Option Date
  assessableAsDeficiencyIgnoringLimit : Bool
  errorAmount : Nat
  deriving Repr,ToJson,FromJson
def wrongAccount (q : Misdirected) :=
  q.deposited.year≥2009 && q.otherAccount && !q.agencyError &&
   q.determinedDesignatedAndTaxpayerOrPreparerOrEROError && q.determinedNoReceiptAndPayeeNotEntitled
structure Direct where
  payeeDemandHere : Bool
  demandBy : Date
  canRecoverHere : Bool
  protestAndAppeal : Bool
  recipientDemandRestoresCredit : Option (Date × Nat)
  deriving Repr,DecidableEq,ToJson
def reclaim (x : Misdirected) : Direct :=
  let other := wrongAccount x
  let byDate := Remedy.laterDate (months x.deposited 24) x.lastNPAMail
  let active := other || x.agencyError || x.otherAgencyDeterminationOfError
  let notice := x.compliantDemandMailed.filter (fun d : Date =>
     x.deposited.stamp≤d.stamp && d.stamp≤byDate.stamp)
  let due := active && notice.isSome
  ⟨other,byDate,due,due && x.assessableAsDeficiencyIgnoringLimit,
     if other && x.writtenAffidavitRequestSatisfiedOrNone then notice.map (fun d => (d,x.errorAmount)) else none⟩
def misdirected : Article "CA:19368" := ⟨onFacts reclaim⟩
theorem proof_first (x : Misdirected) (h : !x.writtenAffidavitRequestSatisfiedOrNone) :
    (reclaim x).recipientDemandRestoresCredit=none := by simp at h; simp [reclaim,h]
def transfer2002 : Article "CA:19365" :=
  ⟨direct (fun q : Nat × Nat × Bool => q.1==2002 && q.2.1≥500 && q.2.2)
    (fun (_year,eligibleTransfer,_electsAndAppliesProperly) => eligibleTransfer)⟩
def recovery (x : Misdirected) : Except String Direct :=
  if x.deposited.year<2026 || !x.deposited.valid || !x.lastNPAMail.valid || x.errorAmount==0 ||
    x.compliantDemandMailed.any (fun d => !d.valid || d.stamp<x.deposited.stamp)
    then .error "Use an identified 2025 refund and verified notice, period and findings."
    else .ok (reclaim x)
def mispaid (proof agency : Bool) (late : Bool) : Misdirected :=
  ⟨⟨2026,4,2⟩,true,agency,false,!agency,true,proof,⟨2030,4,15⟩,
     some ⟨2030,4,if late then 16 else 15⟩,true,2456⟩
inductive ReviewForm where
  | ordinary | tentative6411 | disaster165iPaidEarly
  deriving Repr,DecidableEq
structure Congressional where
  covered : Bool
  cCorporation : Bool
  refund : Nat
  form : ReviewForm
  subsequentOrConnectedDeficiency : Nat
  report : Option Date
  refundDate : Date
def committeeReview (x : Congressional) :=
  let level := if x.cCorporation then 5000000 else 2000000
  let large := x.covered && x.refund>level
  let before := large && x.form == .ordinary
  let after := large && (x.form == .disaster165iPaidEarly ||
      (x.form == .tentative6411 && x.refund-x.subsequentOrConnectedDeficiency>level))
  let enough := !before || x.report.any (fun d => x.refundDate.stamp > (days 30 d).stamp)
  (before,after,enough)
def jointCommittee : Article "US:6405" := ⟨onFacts committeeReview⟩
theorem strictly_above (x : Congressional) (h : x.refund≤2000000) :
   committeeReview x = (false,false,true) := by
  cases eq : x.cCorporation <;> simp [committeeReview,eq,show ¬ x.refund>5000000 by omega,Nat.not_lt.mpr h]
def officerReview : Article "US:6406" :=
  ⟨onFacts (fun q : Bool × Bool × Bool =>
    let (fraud,mathMistake,taxCourtException) := q
    !fraud && !mathMistake && !taxCourtException)⟩
def whenAllowed : Article "US:6407" :=
  ⟨onFacts (fun firstAuthorizedSchedulingOfOverassessment : Date => firstAuthorizedSchedulingOfOverassessment)⟩
def escheat : Article "US:6408" :=
  ⟨direct (fun stateEscheatOrDeathPropertyRuleApplies : Bool => stateEscheatOrDeathPropertyRuleApplies)
           (fun _ => "No refund or interest.")⟩
structure Carryback where
  coveredVerifiedGeneralCarryback : Bool
  lossYearClose : Date
  returnFiled : Date
  extendedReturnDue : Date
  filed : Date
  materialOmissionOrErrorNotCorrectable : Bool
def timelyTentative (x : Carryback) :=
  x.coveredVerifiedGeneralCarryback && x.returnFiled.stamp≤x.filed.stamp &&
    x.filed.stamp≤(months x.lossYearClose 12).stamp
def tentative : Article "US:6411" :=
  ⟨direct timelyTentative (fun x =>
    (days 90 (Remedy.laterDate x.filed (monthEndAfter x.extendedReturnDue 0)),
       x.materialOmissionOrErrorNotCorrectable,"Not a claim except under §6611(f)(4)(B)."))⟩
end TaxLaw.ReleaseRefund
