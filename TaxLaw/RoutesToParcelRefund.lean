import TaxLaw.PublicTakingRoll

namespace TaxLaw.StateProcedureLaw
open Lean CodeConstructionLaw
open California (Date)

/-- Facts concern the particular paid portion for which relief is sought. -/
structure RefundParcel where
  paid : Date
  paidAmount : Nat
  properlyDue : Nat
  duplicated : Bool
  improperCollection : Bool
  unlawfulLevy : Bool
  excessive401AndClericalOrWrongInformation : Bool
  nonexistentImprovement : Bool
  excess1614 : Bool
  excess469 : Bool
  annexed : Option Date
  mistakenNondetachment : Bool
  originalAgencyFoundExcusableNeglect : Bool
  originalFireDistrict : Bool
  annexingAgencyFoundExcusableNeglect : Bool
  stillCollectible56492 : Bool
  otherStatutoryBasis : Bool
  rollExcess : Bool
  correctionOrCancellationAfterPayment : Bool
  reducedValue : Bool
  afterHearing : Bool
  noChangeSinceStartOfLevyYear : Bool
  county5105Approved : Bool
  exemptionPrincipalSection : Nat
  veterans205_5 : Bool
  solelyDueToEligibleAssesseeOrOccupant : Bool
  disabledVeteranOrSpouse : Bool
  deriving Repr, ToJson, FromJson
def improperAnnexation (p : RefundParcel) :=
  p.annexed.any Date.valid && p.mistakenNondetachment && !p.stillCollectible56492 &&
    (p.originalAgencyFoundExcusableNeglect || (p.originalFireDistrict && p.annexingAgencyFoundExcusableNeglect))
def parcelRefundGrounds (p : RefundParcel) :=
  [p.duplicated,p.improperCollection || improperAnnexation p,p.unlawfulLevy,p.excessive401AndClericalOrWrongInformation,
    p.nonexistentImprovement,p.excess1614,p.excess469]
def parcelOverpaid (p : RefundParcel) := p.paidAmount-p.properlyDue
def groundedRefund (p : RefundParcel) :=
  p.paid.valid && parcelOverpaid p>0 && (p.otherStatutoryBasis || (parcelRefundGrounds p).any id)
def listedExemption (p : RefundParcel) :=
  201≤p.exemptionPrincipalSection && p.exemptionPrincipalSection≤242 && !p.veterans205_5
def refundOwner5105 (p : RefundParcel) :=
  groundedRefund p && p.county5105Approved && ParcelRefund.freshOwner p.noChangeSinceStartOfLevyYear (parcelOverpaid p)
def refundExempt5109 (p : RefundParcel) :=
  groundedRefund p && ParcelRefund.otherExempt (listedExemption p && p.solelyDueToEligibleAssesseeOrOccupant) (parcelOverpaid p)
structure WrittenRefund where
  parcel : RefundParcel
  evaluated : Date
  writtenOn : Option Date
  verifiedByPayerOrFiduciary : Bool
  wholeOrPartSpecified : Bool
  groundsSpecified : Bool
  underPerjury : Bool
  excessNotice2635 : Option Date
  extended5321 : Option Date
  refundNotice4836 : Option Date
  appeal1603 : Option Date
  expressClaimInReductionApplication : Bool
  escapeEqualization : Bool
  finalDecision : Option Date
  mailedDecision : Option Date
  advisedSixMonths : Bool
  timeExpiredWithoutHearingOrFinal1604 : Option Date
  deriving Repr, ToJson, FromJson
def writtenParcelDeadline (p : WrittenRefund) : Option Date :=
  let q := p.parcel
  let latest := p.writtenOn.getD p.evaluated
  if q.veterans205_5 && latest.year≥2015 then ParcelRefund.byDate q.paid (.veteran2055 p.refundNotice4836)
  else if p.appeal1603.isNone then ParcelRefund.byDate q.paid (.ordinary p.excessNotice2635 p.extended5321 p.refundNotice4836)
  else
    let mailed := p.mailedDecision.filter (fun m => paidByDate m p.finalDecision)
    let failed := p.timeExpiredWithoutHearingOrFinal1604
    if mailed.isSome && p.advisedSixMonths then p.finalDecision.map (Procedure.months · 6)
    else
      let trigger := (mailed.map (fun d => RollRepair.earlier d failed)).orElse (fun _ => failed)
      trigger.map (Procedure.months · 12)
def writtenParcelClaim (p : WrittenRefund) :=
  let verified := p.verifiedByPayerOrFiduciary && p.wholeOrPartSpecified && p.groundsSpecified
  let limit := writtenParcelDeadline p
  let dates := [p.excessNotice2635,p.extended5321,p.refundNotice4836,p.appeal1603,p.finalDecision,p.mailedDecision,
    p.timeExpiredWithoutHearingOrFinal1604].all (fun d => d.all Date.valid)
  let wrote := verified && paidByDate p.evaluated p.writtenOn &&
    limit.any (fun d => p.writtenOn.any (withinProgram p.parcel.paid d))
  dates && paidByDate p.evaluated (some p.parcel.paid) && (wrote ||
    (p.expressClaimInReductionApplication && paidByDate p.evaluated p.appeal1603))
def writtenParcelRows (src : String) (p : WrittenRefund) : Plan RegionalEffect :=
  let x := p.parcel
  let amount := parcelOverpaid x
  let eligible := groundedRefund x && paidByDate p.evaluated (some x.paid)
  let small := amount<1000000
  let same := x.noChangeSinceStartOfLevyYear
  let waiver := refundOwner5105 x || refundExempt5109 x || (x.veterans205_5 && x.disabledVeteranOrSpouse)
  let ordered := eligible && (waiver || writtenParcelClaim p)
  let appeal := paidByDate p.evaluated p.appeal1603
  let express := appeal && p.expressClaimInReductionApplication
  let modern := (p.writtenOn.getD p.evaluated).year≥2015
  let veteran := modern && x.veterans205_5
  let unadvised := appeal && !express && !veteran && !p.advisedSixMonths
  let date := writtenParcelDeadline p
  let due := fun condition => dueOn (condition && date.any Date.valid) (date.getD p.evaluated)
  let year4 := Procedure.months x.paid 48
  let perjury := p.underPerjury && paidByDate p.evaluated p.writtenOn
  let simple := withinProgram x.paid year4 p.evaluated && amount>0 &&
    ParcelRefund.simplified x.duplicated (x.correctionOrCancellationAfterPayment || x.afterHearing) x.rollExcess perjury amount
  let refund := fun b => regionalAmount b amount
  let rows := match src with
    | "5096" => [regionalRow (ordered && (parcelRefundGrounds x).any id) "Refund taxes paid before or after delinquency." ++
      refund (ordered && (parcelRefundGrounds x).any id)] ++ (parcelRefundGrounds x).map parcelTest
    | "5096.1" => [regionalRow (improperAnnexation x) "Erroneously collected. Deem detachment effective on annexation completion." ++
      startsOn (improperAnnexation x) (x.annexed.getD x.paid) ++ refund (ordered && improperAnnexation x),parcelTest x.stillCollectible56492]
    | "5097.02" => [parcelTest (p.writtenOn.any Date.valid && p.wholeOrPartSpecified && p.groundsSpecified),
      parcelTest p.wholeOrPartSpecified,parcelTest p.groundsSpecified]
    | "5097.2" => [regionalRow simple "Collector or auditor may refund." ++ refund simple ++ dueOn x.paid.valid year4,
      parcelTest x.duplicated,parcelTest (x.rollExcess && amount>2000),parcelTest x.correctionOrCancellationAfterPayment,
      parcelTest (perjury && amount<2000),parcelTest x.afterHearing]
    | "5104" =>
      let owner := ordered && small && same && (x.reducedValue || x.correctionOrCancellationAfterPayment)
      [regionalRow owner "May pay latest roll owner in lieu of payer." ++ refund owner,parcelTest same,parcelTest small]
    | "5105" => [regionalRow (eligible && refundOwner5105 x) "May pay assessee or latest roll owner without claim." ++
      refund (eligible && refundOwner5105 x),parcelTest same,parcelTest small,parcelTest x.county5105Approved]
    | "5109" => [regionalRow (eligible && refundExempt5109 x) "May pay assessee without claim." ++ refund (eligible && refundExempt5109 x),
      parcelTest (listedExemption x),parcelTest x.solelyDueToEligibleAssesseeOrOccupant,parcelTest small]
    | _ => [parcelTest ordered ++ refund ordered,parcelTest p.verifiedByPayerOrFiduciary,
      due (!appeal && !veteran),due unadvised,parcelTest (unadvised && p.mailedDecision.isSome),
      parcelTest (unadvised && p.timeExpiredWithoutHearingOrFinal1604.isSome),due (appeal && !express && !veteran && p.advisedSixMonths),
      due veteran,regionalRow express "Reduction application is sufficient claim." ++
        regionalRow (appeal && !express) "File separate claim within applicable appeal period.",
      regionalRow (appeal && p.escapeEqualization) "May claim on escape or related original assessment.",
      regionalRow (eligible && waiver) "Authorized claim waiver.",parcelTest modern ++ seek (!modern) "Review pre-2015 rules."]
  ⟨src,rows⟩
def wronglyUndetached : RefundParcel :=
  ⟨⟨2025,4,10⟩,245000,155000,false,false,false,false,false,false,false,some ⟨2024,2,15⟩,true,false,true,true,
    false,false,true,true,false,false,true,true,0,false,false,false⟩
def unadvisedRefund : WrittenRefund :=
  ⟨wronglyUndetached,⟨2026,1,19⟩,some ⟨2026,1,18⟩,true,true,true,true,none,none,none,
    some ⟨2025,7,8⟩,false,false,some ⟨2025,12,1⟩,some ⟨2025,12,9⟩,false,none⟩
theorem appeal_notice_changes_refund_period :
    writtenParcelDeadline unadvisedRefund = some ⟨2026,12,9⟩ ∧
    writtenParcelDeadline {unadvisedRefund with advisedSixMonths := true} = some ⟨2026,6,1⟩ ∧
    writtenParcelClaim unadvisedRefund = true := by decide +kernel
structure SupplementalOffset where
  majorityCountyResolution : Bool
  baseYearValueReduced : Bool
  transferred : Option Date
  certifiedStatusAndDate : Bool
  formerOwnerRefund : Nat
  postTransferTaxOnReduction : Nat
  resultingSupplementalChargeToSuccessor : Nat
  deriving Repr, ToJson, FromJson
def supplementOffsetRows (src : String) (p : SupplementalOffset) : Plan RegionalEffect :=
  let ok := p.majorityCountyResolution && p.baseYearValueReduced
  let applies := ok && p.transferred.any Date.valid
  let credit := min p.formerOwnerRefund (min p.postTransferTaxOnReduction p.resultingSupplementalChargeToSuccessor)
  ⟨src,[regionalRow applies "Credit to supplemental tax, then remaining former-owner refund." ++ regionalAmount applies credit ++
    regionalAmount applies (p.formerOwnerRefund-credit),
    regionalRow ok "Claimant certifies transfer status and date under penalty of perjury." ++ parcelTest (ok && p.certifiedStatusAndDate),
    parcelTest p.majorityCountyResolution]⟩
end TaxLaw.StateProcedureLaw
