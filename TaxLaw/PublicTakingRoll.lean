import TaxLaw.ExemptAcquisition
import TaxLaw.CorrectingCountyRolls

namespace TaxLaw.StateProcedureLaw
open Lean CodeConstructionLaw
open California (Date)

structure ExemptTaking where
  facts : RollRepair.Take
  federalAndExemptByUSLaw : Bool
  exemptPublicUnderStateLaw : Bool
  negotiatedPurchase : Bool
  giftOrDevise : Bool
  proposedExemptUse : Bool
  paidAgainstCurrent : Nat
  reimbursedForCanceledPortion : Nat
  payerNotice : Option Date
  refundFiled : Option Date
  unpaidTransferByYear : List Nat
  transferred : Option Date
  priceOrAward : Nat
  collectedFromAgency : Nat
  deriving Repr, ToJson, FromJson
def takingDay (t : RollRepair.Take) := RollRepair.allocationDay t.recorded t.possession t.earliestRightToPossession
def takingPart (t : RollRepair.Take) : Rat :=
  let beginOn : Date := ⟨t.fiscalYear,7,1⟩
  let endOn := Procedure.months beginOn 12
  let basis := t.currentTaxWithCharges.getD (t.priorYearAmountIfUnknown.getD 0)
  (basis : Rat)*(civilDay (takingDay t)-civilDay beginOn : Nat)/(civilDay endOn-civilDay beginOn : Nat)
def takingRefund (p : ExemptTaking) : Rat :=
  let actual := min p.paidAgainstCurrent (p.facts.currentTaxWithCharges.getD 0)
  max 0 ((actual : Rat)-takingPart p.facts-p.reimbursedForCanceledPortion)
def publicTakingRows (src : String) (p : ExemptTaking) : Plan RegionalEffect :=
  let t := p.facts
  let exempt := p.federalAndExemptByUSLaw || p.exemptPublicUnderStateLaw
  let whenTaken := takingDay t
  let dates := t.recorded.valid && t.possession.all Date.valid && t.earliestRightToPossession.all Date.valid
  let ok := exempt && dates && t.exemptionAndDataVerified
  let acquired := ok && (t.purchaseOrEminent || p.giftOrDevise || p.negotiatedPurchase)
  let apportioned := acquired && t.fiscalYear == Supp.fiscal whenTaken
  let early := acquired && whenTaken.year == t.fiscalYear && whenTaken.month < 7 && whenTaken.stamp > t.fiscalYear*10000+101
  let known := t.currentTaxWithCharges.isSome
  let part := takingPart t
  let transfer := ok && !t.powerNow && (t.unpaidAtDefault || t.localEarlyTransfer)
  let balance := (p.unpaidTransferByYear.filter fun n => !RollRepair.smallTax t.localSmallCancellation n).sum
  let credit := if t.localEarlyTransfer then 0 else min balance p.priceOrAward
  let refundable := (apportioned || (src=="5086.2" && early)) && known && takingRefund p>0
  let maxDay := California.Statute.plusDays 60 (p.payerNotice.getD t.recorded)
  let row := regionalRow exempt
  let rows := match src with
    | "5081" => [row "Exempt property.",parcelTest p.federalAndExemptByUSLaw,parcelTest p.exemptPublicUnderStateLaw]
    | "5082" => [startsOn dates whenTaken,parcelTest (dates && whenTaken==t.recorded),
      parcelTest (dates && t.possession==some whenTaken),parcelTest (dates && t.earliestRightToPossession==some whenTaken)]
    | "5082.1" => [row "Acquiring public entity must document acquisition.",row "Give instrument to assessor and auditor.",
      row "Mark date of apportionment." ++ startsOn (exempt && dates) whenTaken,row "Request cancellation for remainder of year.",row "Provide map."]
    | "5084" => [row "Prior-year lien taxes, penalties and costs survive acquisition." ++ regionalAmount exempt t.oldUnpaid,
      row "Pay at escrow closing or from award. Unpaid debt goes to unsecured roll collectible from transferor or entity subject to §§5087–5090."]
    | "5086" => [startsOn apportioned whenTaken,regionalRow apportioned "Through preceding day, pay from escrow or award subject to §5087." ++
      measured (apportioned && known) part,
      regionalRow apportioned "Cancel from this day. Neither party owes that portion." ++
        measured (apportioned && known) ((t.currentTaxWithCharges.getD 0 : Nat)-part),
      regionalRow (apportioned && !known) "Pay collector on prior-year basis. Auditor adjusts roll and charge." ++
        measured (apportioned && !known && t.priorYearAmountIfUnknown.isSome) part ++
        seek (apportioned && !known && t.priorYearAmountIfUnknown.isNone) "Supply previous year's taxes."]
    | "5086.2" => [regionalRow refundable "Auditor processes refund or gives payer written notice of entitlement and §5097 filing requirements." ++
        dueOn (refundable && p.payerNotice.any Date.valid) maxDay,
      regionalRow (refundable && p.payerNotice.any (fun n => p.refundFiled.any (withinProgram n maxDay))) "Claim deemed timely."]
    | "5090" => [regionalRow transfer "Transfer to unsecured under §2921.5. By-year amounts subject to §5089." ++ regionalAmount transfer balance,
      regionalRow transfer "Enter transfer date opposite assessee. Collection limitation runs from transfer." ++
        startsOn (transfer && p.transferred.any Date.valid) (p.transferred.getD whenTaken),
      regionalAmount transfer credit,
      regionalRow transfer "Transferor owes acquiring entity amounts collected from it." ++
        regionalAmount (transfer && p.collectedFromAgency≤credit) p.collectedFromAgency ++
        seek (transfer && p.collectedFromAgency>credit) "Reconcile collection with entity liability cap."]
    | "5091" =>
      let say := regionalRow p.proposedExemptUse
      [say "Notify assessor, collector and independently taxing entities.",say "Within reasonable time after initial budgeting.",
        say "Give approximate extent.",say "Give expected completion of all acquisitions.",say "No new rights or liabilities. Purchase or condemnation valid."]
    | _ => [regionalRow (refundable && p.negotiatedPurchase) "Refund unreimbursed collected portion to payer." ++
      measured (refundable && p.negotiatedPurchase) (takingRefund p),row "Applies to both secured and unsecured payments."]
  ⟨src,rows⟩
def negotiatedTaking : ExemptTaking :=
  ⟨{RollRepair.statePurchase false with localEarlyTransfer := false,unpaidAtDefault := true},
    false,true,true,false,true,365000,80000,some ⟨2026,1,5⟩,some ⟨2026,2,20⟩,[50000],some ⟨2026,7,1⟩,3800000,30000⟩
theorem possession_and_actual_reimbursement :
    takingDay negotiatedTaking.facts = ⟨2025,10,1⟩ ∧ takingPart negotiatedTaking.facts = 92000 ∧
    takingRefund negotiatedTaking = 193000 := by decide +kernel
end TaxLaw.StateProcedureLaw
