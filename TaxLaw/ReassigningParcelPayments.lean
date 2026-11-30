import TaxLaw.CorrectingCountyRolls

namespace TaxLaw.StateProcedureLaw
open Lean CodeConstructionLaw
open California (Date)

structure MiscreditedPayment where
  credit : RollRepair.Wrong
  assesseeOrAgent : Bool
  collectorVerifiedMistake : Date
  returned : Option Date
  wrongAddressKnown : Bool
  formerOwnerBeforeTitleGuarantee : Bool
  deriving Repr, ToJson, FromJson
def miscreditGround (p : MiscreditedPayment) :=
  let q := p.credit
  let tax := RollRepair.isTax q
  let noTarget := match q.pathway with | .tax _ _ n => n | _ => false
  q.protectionAndDatesConfirmed && paidByDate q.cure (some q.originalPayment) &&
    (!tax || noTarget || q.noFault || p.assesseeOrAgent) && noTarget==(q.correctAmount==0) &&
    RollRepair.applicable q
def miscreditRows (src : String) (p : MiscreditedPayment) : Plan RegionalEffect :=
  let q := p.credit
  let tax := RollRepair.isTax q
  let backed := RollRepair.backed q.pathway
  let (absent,expired,undo) := match q.pathway with
    | .tax _ _ n => (n,false,false)
    | .redemption expired _ previouslyRedeemed => (false,expired,previouslyRedeemed)
  let ok := miscreditGround p
  let makeGood := q.correctAmount-q.credited
  let move := ok && q.signedVerifiedFormsNoticesAndHearingsMet && q.extraTendered==makeGood
  let credit := fun b => regionalRow (ok && b) "Cancel erroneous credit. Required additional amount." ++
    regionalAmount (ok && b) (makeGood-q.extraTendered) ++
    regionalRow (move && b) "Transfer payment then refund excess." ++ regionalAmount (move && b) q.credited ++
    regionalAmount (move && b) (q.credited-q.correctAmount)
  let refund := fun b => regionalRow (move && b) "Cancel tax payment and return." ++ regionalAmount (move && b) q.credited
  let liable := fun b => regionalRow (move && b && p.formerOwnerBeforeTitleGuarantee)
    "Notify owner immediately before title guaranty or certificate. Collect personal liability as unsecured tax." ++
    regionalAmount (move && b && p.formerOwnerBeforeTitleGuarantee) q.credited ++
    seek (move && b && !p.formerOwnerBeforeTitleGuarantee) "Identify owner and guaranty or title certificate."
  let ordinary := tax && !backed
  let deadline := ok && RollRepair.countyReturn q && q.noLongerReversible.valid && p.collectorVerifiedMistake.valid
  let verify := q.verifiedAmountToReturn
  let interest := ok && RollRepair.countyReturn q && p.assesseeOrAgent && q.credited>q.correctAmount && verify.valid
  let interestBy := California.Statute.plusDays 60 verify
  let asOf := p.returned.getD q.cure
  let late := interest && asOf.valid && interestBy.stamp<asOf.stamp
  let proof := !tax && q.particularErrorProved
  let timely := paidByDate q.cure (some q.originalPayment) && RollRepair.younger q
  let rows := match src with
    | "4911" => [credit (ordinary && !absent && !q.noFault),credit (ordinary && !absent && q.noFault),
      refund (ordinary && absent),
      dueOn deadline (California.Statute.plusDays 60 (OwnerRedemption.laterDate p.collectorVerifiedMistake q.noLongerReversible)),
      regionalRow interest "Exclude ordinary §5151 interest. If late, pay from verification." ++ dueOn interest interestBy ++ startsOn late verify]
    | "4911.1" => [credit (tax && backed && !absent) ++ liable (tax && backed && !absent),
      refund (tax && backed && absent) ++ liable (tax && backed && absent)]
    | "4920" => [parcelTest (ok && !tax),parcelTest proof,parcelTest (!tax && !expired),parcelTest timely,parcelTest (!tax && !backed),
      parcelTest (proof && q.noFault),parcelTest (!tax && !expired),parcelTest timely,parcelTest (!tax && backed),
      credit (!tax && !backed) ++ regionalRow (move && !tax && !backed && undo) "Cancel unintended redemption.",
      credit (!tax && backed) ++ liable (!tax && backed)]
    | _ =>
      let covered := tax == (src=="4913")
      [regionalRow (covered && ok) "Registered mail to unintended assessee or agent at last known address regarding proposed transfer." ++
        regionalRow (covered && ok && !tax) "Use last roll assessee." ++
        regionalRow (covered && ok && !tax && !p.wrongAddressKnown) "Address to county seat.",
       liable (covered && !absent && (backed || (!tax && p.formerOwnerBeforeTitleGuarantee)))]
  ⟨src,rows⟩
def wrongParcelCredit (item : RollRepair.Item) (blameless : Bool) : MiscreditedPayment :=
  ⟨⟨item,⟨2024,3,5⟩,⟨2025,8,10⟩,blameless,true,true,140000,100000,0,
    ⟨2025,6,1⟩,⟨2025,6,20⟩,true⟩,true,⟨2025,5,29⟩,some ⟨2025,8,10⟩,false,true⟩
theorem innocent_credit_survives_transfer :
    miscreditGround (wrongParcelCredit (.redemption false true true) true) = true ∧
    miscreditGround (wrongParcelCredit (.redemption false true true) false) = false ∧
    miscreditGround (wrongParcelCredit (.redemption true false true) true) = false := by decide +kernel

structure CorrectedRelevy where
  noticeSent : Date
  demanded : Option Date
  anyTaxable : Bool
  boardEnforces : Bool
  lienDateTaxableValue : Nat
  originalRatePPM : Nat
  finalJudgmentInvalidates : Bool
  rateUnderControllerDirectionsPPM : Option Nat
  deriving Repr, ToJson, FromJson
def relevyRows (src : String) (p : CorrectedRelevy) : Plan RegionalEffect :=
  let last := California.Statute.plusDays 10 p.noticeSent
  let rate := if p.finalJudgmentInvalidates then p.rateUnderControllerDirectionsPPM else some p.originalRatePPM
  let row := regionalRow p.boardEnforces
  if src=="4947" then ⟨src,[regionalRow true "Give cancellation notice.",regionalRow true "State grounds.",
    regionalRow true "Collection enforced unless cause shown.",regionalRow true "Offer hearing." ++ dueOn p.noticeSent.valid last,
    regionalRow (p.demanded.any (withinProgram p.noticeSent last)) "Set board hearing. Enforcement decision final." ++
      regionalRow p.anyTaxable "Order collection of corrected tax for original year."]⟩
  else ⟨src,[regionalAmount p.boardEnforces p.lienDateTaxableValue,
    row "Enter on cancellation-year roll with canceled year and board enforcement date.",
    row "Original rate subject to final judgments as directed by Controller. Only ordinary entry-year charges." ++
      measured (p.boardEnforces && rate.isSome) ((p.lienDateTaxableValue : Rat)*(rate.getD 0)/1000000) ++
      seek (p.boardEnforces && rate.isNone) "Obtain Controller-directed remedy for invalid levy.",
    row "Distribute as original-year delinquent taxes.",row "Enforce like ordinary taxes on entry roll."]⟩
end TaxLaw.StateProcedureLaw
