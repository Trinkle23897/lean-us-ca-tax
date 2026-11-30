import TaxLaw.AgencyPurchasesOfLand
import TaxLaw.AuctionsOfDefaultedLand

namespace TaxLaw.StateProcedureLaw
open Lean CodeConstructionLaw
open California (Date)
structure AgencyAgreement where
  hearing : TaxAgreementHearing
  controllerSignedApproved : Bool
  registeredToAllOrWaiver : Bool
  mailed : Option Date
  allWaived : Bool
  publicNoticeDate : Date
  effective : Secured.Moment
  candidateIsDefaultedPortion : Bool
  optionExpiresOn : Option Date
  eligibilityAndOtherControllerTermsSatisfied : Bool
  rightPreviouslyEnded : Bool
  portionRedemption : Option Secured.Moment
  amountDue : Nat
  paidPerTerms : Nat
  publicOwnedLeasedRentedOrContractSale : Bool
  agreedInLieuPayment : Option Nat
  ratesInPrecedingFiscalYear : List Nat
  deriving Repr, ToJson, FromJson
def agreementWindow (p : AgencyAgreement) :=
  let d := p.effective.day
  let approval := landHearings p.hearing
  let ready := DefaultSale.boardApplies approval && p.controllerSignedApproved && p.eligibilityAndOtherControllerTermsSatisfied
  let served := p.allWaived || (p.registeredToAllOrWaiver && p.mailed.any (fun t =>
    t.valid && approval.decision.stamp ≤ t.stamp && DefaultSale.noticeWindow 45 60 t d))
  ready && served && p.candidateIsDefaultedPortion && p.publicNoticeDate.valid &&
    approval.decision.stamp ≤ p.publicNoticeDate.stamp && momentOk p.effective &&
    (DefaultSale.earliest p.publicNoticeDate).value ≤ p.effective.value &&
    p.optionExpiresOn.all (withinProgram d (Procedure.months d 36)) && p.portionRedemption.all momentOk
def availableUnderAgreement (p : AgencyAgreement) :=
  agreementWindow p && (p.rightPreviouslyEnded || !DefaultSale.beforeAuction p.effective p.portionRedemption)
def agreementDeliveryRows (src : String) (p : AgencyAgreement) : Plan RegionalEffect :=
  let signed := DefaultSale.boardApplies (landHearings p.hearing) && p.controllerSignedApproved
  let remains := availableUnderAgreement p
  let deed := remains && p.amountDue ≤ p.paidPerTerms
  let notice := regionalRow signed
  let inLieu := deed && p.publicOwnedLeasedRentedOrContractSale && p.agreedInLieuPayment.isSome
  let sum := p.ratesInPrecedingFiscalYear.sum
  let shares := p.ratesInPrecedingFiscalYear.flatMap fun (r : Nat) =>
    measured (inLieu && sum>0) (((p.agreedInLieuPayment.getD 0 : Nat) : Rat)*r/sum)
  let rows := match src with
  | "3793" => [regionalRow true "Agreement may cover separate interests and options.",
    regionalRow p.candidateIsDefaultedPortion "Parcel boundaries do not limit scope.",
    regionalRow p.candidateIsDefaultedPortion "Allow different prices and terms by portion and an option over remainder." ++
      dueOn p.optionExpiresOn.isSome (Procedure.months p.effective.day 36)]
  | "3791.5" => [regionalRow inLieu "Board and agency may agree to in-lieu payment to treasurer during public ownership." ++
      regionalAmount inLieu (p.agreedInLieuPayment.getD 0),regionalRow inLieu "Collect and distribute per §4656.2 in fund order." ++
      shares ++ seek (inLieu && sum == 0) "Verify preceding fiscal year's county and district tax rates."]
  | "3797" => [notice "Publish agreement particulars.", notice "Substantially describe agreed property.",
    notice "Name last assessee on last equalized or last prior roll with assessment.",notice "Name buyer, agreement or option and Controller approval.",
    notice "Copy on file with board.",regionalRow (signed && !p.rightPreviouslyEnded) "Unless redeemed earlier, right ends on effectiveness.",
    notice "State effective time and date." ++ startsOn signed p.effective.day,
    notice "State right of §4675 parties to claim excess over liens and costs.", notice "Explain notice of excess."]
  | _ => [regionalRow deed "Execute free deed for unredeemed portion upon effectiveness and performance." ++
    seek (!agreementWindow p) "Check parties, authorization, notice, price and effective time.",
    parcelTest (remains && p.amountDue == 0),parcelTest (deed && p.amountDue > 0),
    regionalRow deed "Promptly deliver to recorder and send conformed copy to Controller. Recording and copies free."]
  ⟨src,rows⟩
def executedParcelDeal : AgencyAgreement :=
  ⟨agencyHearing,true,true,some ⟨2026,5,3⟩,false,⟨2026,6,10⟩,⟨⟨2026,7,1⟩,1021⟩,true,none,true,false,none,
   999999,999999,true,some 15000,[4,5,6]⟩
theorem agency_sale_time :
    availableUnderAgreement executedParcelDeal ∧
    availableUnderAgreement {executedParcelDeal with portionRedemption := some ⟨⟨2026,7,1⟩,1020⟩} = false ∧
    agreementWindow {executedParcelDeal with effective := ⟨⟨2026,7,1⟩,1020⟩} = false := by decide +kernel
structure RecordedEncumbrance where
  burden : DefaultSale.Burden
  unpaidBondOrTax : Nat
  salesProceedsApplied : Nat
  foreclosureJudgment : Nat
  deriving Repr, ToJson, FromJson
def burdenClassification (p : RecordedEncumbrance) : Nat × DefaultSale.Burden :=
  let unpaid := p.unpaidBondOrTax > p.salesProceedsApplied
  let kind := p.burden
  match kind with
  | .ordinaryPrior => (0,kind)
  | .laterSecuredInstallment => (1,kind)
  | .nonconsentingAgency => (2,kind)
  | .specialAssessment _ => (3,kind)
  | .easementSeparateRecordWaterOrRecordRestriction => (4,kind)
  | .qualifyingRecordedOfferOrOption => (5,kind)
  | .improvementBond _ collecting => (6,.improvementBond unpaid collecting)
  | .federal _ => (7,kind)
  | .melloRoos _ collecting => (8,.melloRoos unpaid collecting)
theorem foreclosing_public_bond_survives (debt proceeds judgment : Nat) (estimate : Bool) :
    DefaultSale.survives
      (burdenClassification ⟨.improvementBond estimate true,debt,proceeds,judgment⟩).2 = .ok true := by
  simp [burdenClassification,DefaultSale.survives]
def burdenRows (src : String) (p : RecordedEncumbrance) : Plan RegionalEffect :=
  let (id,kind) := burdenClassification p
  let validity := (DefaultSale.survives kind).toOption
  let retain := fun i => regionalRow (id == i && validity == some true) "Survives conveyance."
  let bond := fun i => retain i ++ regionalAmount (id == i) (p.unpaidBondOrTax-p.salesProceedsApplied) ++
    regionalRow (id == i && p.foreclosureJudgment > 0) "Preserve entire foreclosure judgment." ++
    regionalAmount (id == i && p.foreclosureJudgment > 0) p.foreclosureJudgment
  ⟨src,[regionalRow (validity == some false) "Purchaser takes free of prior encumbrance.",
    retain 1,retain 2,retain 3,retain 4,retain 5,bond 6,retain 7 ++
    seek (id == 7 && validity.isNone) "Check federal discharge, date, priority and service.",bond 8]⟩
structure DeedReport where
  agency : TaxAgencyObjection
  deedExecuted : Date
  pricePaid : Nat
  advertisingCost : Nat
  recordingCost : Nat
  stateOrCounty : Bool
  entitledToLevy : Bool
  copyMailed : Option Date
  countyCollectsForDistrict : Bool
  allClaimsCorrectOrDisputesSettled : Bool
  timelyShareClaim : Bool
  agencyShare : Nat
  stateShare : Nat
  deriving Repr, ToJson, FromJson
def deedReportRows (src : String) (q : DeedReport) : Plan RegionalEffect :=
  let p := q.agency
  let sale := p.proposedSale
  let agencySale := src == "3811" || src == "3805"
  let deed := q.deedExecuted.valid && sale.valid && sale.stamp ≤ q.deedExecuted.stamp
  let act := if agencySale then deed else sale.valid
  let row := regionalRow act
  let who := row "Identify buyer."
  let price := regionalAmount act q.pricePaid
  let objected := agencyObjects p
  let copy := act && p.taxAgency && !objected && !p.revenueDistrict && !q.stateOrCounty && q.entitledToLevy
  let settle := act && q.allClaimsCorrectOrDisputesSettled
  let direct := act && p.taxAgency && p.revenueDistrict && q.countyCollectsForDistrict
  let rows := match src with
  | "3710" => [row "Usual conveyance provisions.",row "Recite lawful levy, lien and default.",
    row "Recite statutory sale.", regionalRow objected "Name objector and state objection.",
    who ++ price ++ row "State date.",row "Convey according to law."]
  | "3805" => [row "Usual conveyance provisions.",row "Recite legal levy, lien and §3691 power.",
    who,row "Include conditions needed for agreed public use and compliance."]
  | "3718" => [row "Deposit as taxes. Immediately report to treasurer and send duplicate to auditor.",
    regionalAmount act q.advertisingCost,price,row "Give both rolls' year, page and parcel number.",
    regionalAmount act q.recordingCost]
  | "3720" => [regionalRow copy "Auditor mails duplicate and claim notice to governing board clerk or secretary.",
    regionalRow copy "Describe property.",dueOn (copy && q.copyMailed.any Date.valid)
      (California.Statute.plusDays 60 (q.copyMailed.getD sale)),parcelTest copy]
  | "3724" => [regionalRow settle "Board orders trust distribution. Auditor mails warrants. State in next semiannual settlement." ++
    regionalAmount (settle && copy && q.timelyShareClaim) q.agencyShare ++ regionalAmount settle q.stateShare,
    regionalRow direct "Chapter 1.3 share without report copy or claim." ++ regionalAmount direct q.agencyShare]
  | _ => [row (if agencySale then "On execution report to Controller, assessor and auditor." else "Report to assessor.") ++
      dueOn act (if agencySale then q.deedExecuted else California.Statute.plusDays 30 sale),
    who,row (if agencySale then "Sale effective and deed transfer dates." else "Sale date."),price,row "Property description."]
  ⟨src,rows⟩
def deedWithClaim : DeedReport :=
  ⟨{(agencyApplication true) with certifiedResolutionToCollector := none},⟨2026,8,7⟩,1250000,6000,1200,false,true,
    some ⟨2026,8,3⟩,false,true,true,120000,1000⟩
end TaxLaw.StateProcedureLaw
