import TaxLaw.PenaltyRelief
namespace TaxLaw.RollRepair
open SourceReading Procedure Merchants Lean
inductive Item where
 | tax (titleIssued paymentAfterTitle noOtherPropertyHere : Bool)
 | redemption (rightTerminated interveningProtectedParty priorCreditRedeemedWrongParcel : Bool)
 deriving Repr,ToJson,FromJson
structure Wrong where
 pathway : Item
 originalPayment : Date
 cure : Date
 noFault : Bool
 particularErrorProved : Bool
 signedVerifiedFormsNoticesAndHearingsMet : Bool
 credited : Nat
 correctAmount : Nat
 extraTendered : Nat
 verifiedAmountToReturn : Date
 noLongerReversible : Date
 protectionAndDatesConfirmed : Bool
 deriving Repr,ToJson,FromJson
def younger (q : Wrong) : Bool := q.cure.stamp<(months q.originalPayment 24).stamp
def applicable (q : Wrong) : Bool :=
 q.particularErrorProved && match q.pathway with
 | .tax false .. => younger q
 | .tax true afterTitle noTarget => if noTarget then afterTitle else q.noFault
 | .redemption expired intervened _ => !expired && younger q && (!intervened || q.noFault)
theorem lost_right (q : Wrong) (a b : Bool) :
 applicable {q with pathway:=.redemption true a b}=false := by simp [applicable]
def backed (p : Item) :=
 match p with | .tax t .. => t | .redemption _ b _ => b
def countyReturn (q : Wrong) : Bool :=
 match q.pathway with | .tax false _ noTarget => !q.noFault || noTarget | _ => false
structure Reapplied where
 groundProved : Bool
 shortageToSupply : Nat
 movedOrReturned : Bool
 excessRefund : Nat
 cancelErroneousRedemption : Bool
 collectPersonalLiabilityUnsecured : Bool
 transferOrReturnDeadline : Option Date
 interestFromIfDelayedRefund : Option Date
 deriving Repr,ToJson,DecidableEq
def reapply (q : Wrong) : Except String Reapplied := do
 if !q.protectionAndDatesConfirmed ||
    ![q.cure,q.originalPayment,q.verifiedAmountToReturn,q.noLongerReversible].all (·.valid) ||
    q.originalPayment.stamp>q.cure.stamp || q.verifiedAmountToReturn.stamp>q.cure.stamp ||
    q.cure.year != 2025 then throw "Check payment, property, post-title protection and date."
 let noProperty := match q.pathway with | .tax _ _ n => n | _ => false
 if noProperty != (q.correctAmount==0) || q.extraTendered>q.correctAmount-q.credited then
   throw "Unrelated property or excess additional amount."
 let eligible := applicable q
 let shortage := q.correctAmount-q.credited-q.extraTendered
 let move := eligible && q.signedVerifiedFormsNoticesAndHearingsMet && shortage==0
 let undo := match q.pathway with | .redemption _ false true => move | _ => false
 let refund := if move then q.credited-q.correctAmount else 0
 let within60 := eligible && countyReturn q
 let later := OwnerRedemption.laterDate q.verifiedAmountToReturn q.noLongerReversible
 let interest := within60 && refund>0 &&
    civilDay q.cure>civilDay q.verifiedAmountToReturn+60
 return ⟨eligible,shortage,move,refund,undo,move && backed q.pathway,
    if within60 then some (California.Statute.plusDays 60 later) else none,
    if interest then some q.verifiedAmountToReturn else none⟩
def isTax (w : Wrong) := match w.pathway with | .tax .. => true | _ => false
def voucher (q : Bool × Bool × Bool) := q.1 && (!q.2.1 || q.2.2)
def demand (mailed request : Date) (copies collectorHasOne : Bool) :=
 DefaultSale.noticeWindow 0 10 mailed request && copies && collectorHasOne
def shortfall (p : Nat × Nat) := p.2-p.1
def surplus (p : Nat × Nat) := p.1-p.2
theorem one_or_the_other (p : Nat × Nat) : surplus p=0 ∨ shortfall p=0 := by
 unfold surplus shortfall; omega
def wrongParcel : Article "CA:4911" :=
  ⟨direct (fun w : Wrong => isTax w && !backed w.pathway) reapply⟩
def titleGuarantee : Article "CA:4911.1" :=
  ⟨direct (fun w : Wrong => isTax w && backed w.pathway) reapply⟩
def wrongRedemption : Article "CA:4920" :=
  ⟨direct (fun w : Wrong => !isTax w) reapply⟩
def voucher0 : Article "CA:4912" :=
  ⟨onFacts voucher⟩
def voucher1 : Article "CA:4921" :=
  ⟨onFacts voucher⟩
def mailWrong0 : Article "CA:4913" :=
  ⟨onFacts (fun q : Bool × Bool × Bool × Bool =>
    let (canceled,registeredLastAddress,personalLiability,noticeFormerOwner) := q
    !canceled || (registeredLastAddress && (!personalLiability || noticeFormerOwner)))⟩
def mailWrong1 : Article "CA:4922" :=
  ⟨onFacts (fun q : Bool × Bool × Bool × Bool =>
    let (canceled,registeredLastAddress,personalLiability,noticeFormerOwner) := q
    !canceled || (registeredLastAddress && (!personalLiability || noticeFormerOwner)))⟩
def demandHearing0 : Article "CA:4914" :=
  ⟨onFacts (fun q : Date × Date × Bool × Bool =>
    let (mailed,requested,duplicate,oneWithCollector) := q
    demand mailed requested duplicate oneWithCollector)⟩
def demandHearing1 : Article "CA:4923" :=
  ⟨onFacts (fun q : Date × Date × Bool × Bool =>
    let (mailed,requested,duplicate,oneWithCollector) := q
    demand mailed requested duplicate oneWithCollector)⟩
def makeGood0 : Article "CA:4915" :=
  ⟨onFacts shortfall⟩
def makeGood1 : Article "CA:4924" :=
  ⟨onFacts shortfall⟩
def refundExtra0 : Article "CA:4916" :=
  ⟨onFacts surplus⟩
def refundExtra1 : Article "CA:4925" :=
  ⟨onFacts surplus⟩
def unenforceable : Article "CA:4946" :=
  ⟨onFacts (fun q : Bool × Bool × Bool × Bool =>
    let (proofOfDefect,order,taxable,finalCourt) := q
    (proofOfDefect && order,finalCourt || (proofOfDefect && order && taxable)))⟩
def relevyHearing : Article "CA:4947" :=
  ⟨onFacts (fun q : Date × Date =>
    let (sent,demandDate) := q
    DefaultSale.noticeWindow 0 10 sent demandDate)⟩
def relevy : Article "CA:4948" :=
  ⟨onFacts (fun q : Bool × Bool × Nat × Nat × Nat × Nat =>
    let (ordered,judgmentOnRate,lienValue,ratio,originalRate,controllerAdjusted) := q
    if ordered then historicTax lienValue ratio (if judgmentOnRate then controllerAdjusted else originalRate) else none)⟩
end TaxLaw.RollRepair
