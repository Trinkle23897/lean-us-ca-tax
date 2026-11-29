import TaxLaw.SpecialDeadlines
namespace TaxLaw.ExciseReimbursement
open SourceReading Procedure Merchants Lean
def publicDays (excess : Nat) := if excess > 5000000 then 10 else 0
structure Reimburse where
 paid : Nat
 legallyRequired : Nat
 otherDue : Nat
 otherPayable : Nat
 futureOffsetAuthorizedAndChosen : Bool
 deriving Repr,ToJson,FromJson
structure Allocated where
 certified : Nat
 nowCredit : Nat
 cashRefund : Nat
 availableAgainstFuture : Nat
 publicDaysAtLeast : Nat
 deriving DecidableEq,Repr,ToJson
def overpaid (payable allowLater : Bool) (x : Reimburse) : Allocated :=
 let e := x.paid - x.legallyRequired
 let taken := min e (if payable then x.otherPayable else x.otherDue)
 let hold := if allowLater && x.futureOffsetAuthorizedAndChosen then e-taken else 0
 ⟨e,taken,e-taken-hold,hold,publicDays e⟩
theorem disjoint_uses (now future : Bool) (x : Reimburse) :
 let a := overpaid now future x
 a.nowCredit + a.cashRefund + a.availableAgainstFuture = a.certified ∧
 (a.cashRefund = 0 ∨ a.availableAgainstFuture = 0) := by
 unfold overpaid; dsimp; grind
def dieselExcess (x : Reimburse) : Except String Allocated :=
 if x.otherPayable > x.otherDue then .error "Payable exceeds total due."
 else .ok (overpaid true true x)
def dispute (more future : Bool) : Reimburse :=
 ⟨if more then 6000001 else 6000000,1000000,200000,100000,future⟩
def utility (paidToAgency notCollectedOrReturnedEstablished : Bool) :=
 if paidToAgency && notCollectedOrReturnedEstablished then "mayCreditOrRefundCollector" else "consumer"
structure ExcessCharged where
 identifiedPaymentAsTaxAndNotified : Bool
 excessPaid : Nat
 refusedOrFailed : Bool
 remitted : Nat
 sameActivityDebtOfCollector : Nat
 sameActivityDebtOfCustomer : Nat
 solidWaste48008 : Bool
def reversePayment (customer waste : Bool) (x : ExcessCharged) :=
 let r := if x.identifiedPaymentAsTaxAndNotified && !(waste && x.solidWaste48008)
          then x.excessPaid else 0
 let state := if x.refusedOrFailed then r else 0
 let credit := min (min x.remitted state)
   (if customer then x.sameActivityDebtOfCustomer else x.sameActivityDebtOfCollector)
 (r-state,state,credit,state-credit)
theorem excess_not_charged_twice (c w : Bool) (x : ExcessCharged) :
 (reversePayment c w x).1 = 0 ∨ (reversePayment c w x).2.1 = 0 := by
 unfold reversePayment; dsimp; grind
structure LostStock where
 licenseeHeldForSaleAndPaidTax : Bool
 qualifyingStateLoss : Bool
 theft : Bool
 satisfactoryProofOfUnsaleableLoss : Bool
 otherwiseReimbursed : Bool
 lost : Date
 filed : Date
 taxInPrice : Nat
 deriving Repr,ToJson,FromJson
structure LostRefund where
 mayRefund : Bool
 amount : Nat
 interest : Nat
 deriving DecidableEq,Repr,ToJson
def disaster (x : LostStock) : LostRefund :=
 let ok := x.licenseeHeldForSaleAndPaidTax && x.qualifyingStateLoss && !x.theft &&
   x.satisfactoryProofOfUnsaleableLoss && !x.otherwiseReimbursed && x.lost.valid && x.filed.valid &&
   withinMonths x.lost 6 x.filed && x.taxInPrice ≥ 25000
 ⟨ok,if ok then x.taxInPrice else 0,0⟩
theorem theft_bar (x : LostStock) (h : x.theft) : (disaster x).mayRefund = false := by simp [disaster,h]
def oneLoss (tax : Nat) (theft : Bool) : LostStock :=
 ⟨true,true,theft,true,false,⟨2025,3,10⟩,⟨2025,9,10⟩,tax⟩
def certify_30361 : Article "CA:30361" :=
  ⟨onFacts (overpaid true false)⟩
def certify_60521 : Article "CA:60521" :=
  ⟨onFacts (overpaid true true)⟩
def certify_8126 : Article "CA:8126" :=
  ⟨onFacts (fun excess : Nat => (excess,publicDays excess,"Certify to Controller"))⟩
def certify_9151 : Article "CA:9151" :=
  ⟨onFacts (fun q : Reimburse × Bool =>
    let (a,userOverpaidRequiredVendorWith8732Receipt) := q
    (overpaid true true a,userOverpaidRequiredVendorWith8732Receipt))⟩
def certify_46501 : Article "CA:46501" :=
  ⟨onFacts (overpaid false false)⟩
def certify_50139 : Article "CA:50139" :=
  ⟨certify_46501.rule⟩
def certify_55221 : Article "CA:55221" :=
  ⟨certify_46501.rule⟩
def certify_11551 : Article "CA:11551" :=
  ⟨certify_30361.rule⟩
def certify_38601 : Article "CA:38601" :=
  ⟨certify_30361.rule⟩
def certify_40111 : Article "CA:40111" :=
  ⟨onFacts (fun q : Reimburse × Bool × Bool =>
    let (a,collectorRemitted,uncollectedOrRepaid) := q
    (overpaid true false a,utility collectorRemitted uncollectedOrRepaid))⟩
def certify_41100 : Article "CA:41100" :=
  ⟨certify_40111.rule⟩
def certify_32401 : Article "CA:32401" :=
  ⟨certify_46501.rule⟩
def certify_43451 : Article "CA:43451" :=
  ⟨certify_46501.rule⟩
def certify_45651 : Article "CA:45651" :=
  ⟨certify_46501.rule⟩
def controller_8127 : Article "CA:8127" :=
  ⟨certify_46501.rule⟩
def remit_43451_5 : Article "CA:43451.5" :=
  ⟨onFacts (reversePayment false false)⟩
def remit_46501_5 : Article "CA:46501.5" :=
  ⟨remit_43451_5.rule⟩
def remit_50139_5 : Article "CA:50139.5" :=
  ⟨remit_43451_5.rule⟩
def remit_60521_5 : Article "CA:60521.5" :=
  ⟨remit_43451_5.rule⟩
def remit_8127_5 : Article "CA:8127.5" :=
  ⟨remit_43451_5.rule⟩
def remit_9151_5 : Article "CA:9151.5" :=
  ⟨remit_43451_5.rule⟩
def remit_30361_5 : Article "CA:30361.5" :=
  ⟨onFacts (reversePayment true false)⟩
def remit_45651_5 : Article "CA:45651.5" :=
  ⟨onFacts (reversePayment false true)⟩
def remit_55221_5 : Article "CA:55221.5" :=
  ⟨remit_43451_5.rule⟩
def illegal_32440 : Article "CA:32440" :=
  ⟨onFacts (fun q : Nat × Nat =>
    let (determined,due) := q
    let cancel := determined - due; (cancel,publicDays cancel))⟩
def illegal_43491 : Article "CA:43491" :=
  ⟨illegal_32440.rule⟩
def illegal_45801 : Article "CA:45801" :=
  ⟨illegal_32440.rule⟩
def illegal_60581 : Article "CA:60581" :=
  ⟨illegal_32440.rule⟩
def illegal_46551 : Article "CA:46551" :=
  ⟨illegal_32440.rule⟩
def illegal_50151 : Article "CA:50151" :=
  ⟨illegal_32440.rule⟩
def illegal_55281 : Article "CA:55281" :=
  ⟨illegal_32440.rule⟩
def illegal_11596 : Article "CA:11596" :=
  ⟨illegal_32440.rule⟩
def illegal_30421 : Article "CA:30421" :=
  ⟨illegal_32440.rule⟩
def illegal_8191 : Article "CA:8191" :=
  ⟨illegal_32440.rule⟩
def damage_32407 : Article "CA:32407" :=
  ⟨onFacts disaster⟩
def intentional_46507 : Article "CA:46507" :=
  ⟨asRule Procedure.overpayment⟩
def serve_30365 : Article "CA:30365" :=
  ⟨asRule (disallowedNotice "deficiency procedure")⟩
def serve_32404 : Article "CA:32404" :=
  ⟨asRule (disallowedNotice "32271")⟩
def serve_43454 : Article "CA:43454" :=
  ⟨asRule (disallowedNotice "43201")⟩
def serve_46505 : Article "CA:46505" :=
  ⟨asRule (disallowedNotice "46202")⟩
def erroneous_30381 : Article "CA:30381" :=
  ⟨onFacts (fun q : Nat × Date × Date × Bool =>
    let (error,warrantOrCredit,today,fraud) := q
    (error,if fraud || withinMonths warrantOrCredit 36 today then error else 0))⟩
def erroneous_38621 : Article "CA:38621" :=
  ⟨erroneous_30381.rule⟩
def erroneous_40135 : Article "CA:40135" :=
  ⟨erroneous_30381.rule⟩
def erroneous_41114_1 : Article "CA:41114.1" :=
  ⟨erroneous_30381.rule⟩
def prosecute_30383 : Article "CA:30383" :=
  ⟨direct (fun recoveryAction : Bool => recoveryAction) (fun _ => "Attorney General shall prosecute")⟩
def prosecute_8173 : Article "CA:8173" :=
  ⟨prosecute_30383.rule⟩
def prosecute_9183 : Article "CA:9183" :=
  ⟨prosecute_30383.rule⟩
def principal_11597 : Article "CA:11597" :=
  ⟨onFacts (fun q : Nat × Bool × Bool × Nat × Nat × Nat × Nat × Nat × Bool × Bool =>
    let (sectionNumber,diligentReasonableBeyond,inadvertent,delinquent,shortage,paid,mailed,petition,sworn,otherProcedure) := q
    [11341,11354,11405,11430].contains sectionNumber && ((diligentReasonableBeyond && withinDays delinquent 30 paid) || (inadvertent && withinDays shortage 10 paid)) && (otherProcedure || (sworn && petition ≤ max paid mailed + 20)))⟩
end TaxLaw.ExciseReimbursement
