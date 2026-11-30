import TaxLaw.StatementsAfterPropertyTransfer
namespace TaxLaw.StateProcedureLaw
open Lean CodeConstructionLaw
open California (Date)

structure PossessionReport where
  facts : RealEstateLaw.ExemptLease
  alternativeRenewalFilings : Bool
  ownerNameAddress : Bool
  holderNamesAddresses : Bool
  identifiesPartiesAndInterests : Bool
  types : Bool
  description : Bool
  dates : Bool
  consideration : Bool
  termAndOptions : Bool
  subleases : Bool
  originalRemainingTermAndMasterPrice : Bool
  assignments : Bool
  originalRemainingTermAndUnderlyingPrice : Bool
  deriving Repr, ToJson, FromJson
def landReportRows (src : String) (p : PossessionReport) : Plan RegionalEffect :=
  let state := src == "480.6"
  let x := p.facts
  let publicOwner := x.stateOrLocalFeeOwner && x.taxablePossessoryInterest
  let required := if state then publicOwner && !p.alternativeRenewalFilings
    else x.countyElection && x.exemptRealty && x.createdRenewedSubleasedOrAssigned
  let deadline := if state then Procedure.months {x.lien with day := 15} 1 else California.Statute.plusDays 60 x.transaction
  let item := fun b => parcelTest (required && b)
  let sublease := !p.subleases || p.originalRemainingTermAndMasterPrice
  let assignment := !p.assignments || p.originalRemainingTermAndUnderlyingPrice
  ⟨src,[regionalRow (state && x.stateOrLocalFeeOwner && x.renewalOfPossession) "Holder excused from both renewal reports." ++
    regionalRow (state && publicOwner) "Public owner files required renewal reports or annual usage report." ++
    regionalRow required "Owner reports to county assessor." ++ dueOn required deadline,
    item p.ownerNameAddress,item (p.holderNamesAddresses && (state || p.identifiesPartiesAndInterests)),item p.types,
    item p.description,item p.dates,item (p.consideration && p.termAndOptions && sublease && assignment),
    item p.consideration,item p.termAndOptions,item (p.subleases && sublease),item (p.assignments && assignment),
    regionalRow (state && publicOwner) "No interest or penalty on holder for government default." ++
      regionalRow (!state && x.countyElection) "Supervisors elected by ordinance or resolution."]⟩
structure LifeAccountTransfer where
  transaction : Title.LifeTransfer
  perjury : Bool
  account : Bool
  parties : Bool
  dateAndConsideration : Bool
  contactNameAndAddress : Bool
  additionalGermaneItems : Bool
  asOf : Date
  deriving Repr, ToJson, FromJson
def lifeAccountRows (src : String) (p : LifeAccountTransfer) : Plan RegionalEffect :=
  let x := p.transaction
  let needed := x.day.stamp≥19960101 && x.toOrFromDomestic10506OrForeignEquivalent
  let elements := p.account && p.parties && p.dateAndConsideration && p.contactNameAndAddress && p.additionalGermaneItems
  let signed := Title.validSigner (some .corporation) x.signedBy
  let complete := elements && signed && p.perjury && x.completeInPersonOrProperPrepaidMail
  let item := fun b => parcelTest (needed && b)
  let due := California.Statute.plusDays 45 x.day
  let penalty := Title.insurerPenalty {x with completeInPersonOrProperPrepaidMail := complete}
  ⟨src,[regionalRow needed "Separate account transfer statement in addition to 441, 480 and entity reports.",
    item complete,item p.perjury,item elements,item p.account,item p.parties,item p.dateAndConsideration,
    item p.contactNameAndAddress,item p.additionalGermaneItems,regionalRow needed "Only relevant items.",
    item signed,item x.completeInPersonOrProperPrepaidMail,
    dueOn needed due ++ regionalAmount (needed && p.asOf.stamp>due.stamp) (100*penalty)]⟩

structure OwnershipCharge where
  required : Bool
  entityReport480_1or2 : Bool
  event : Option Date
  properWrittenRequest : Option Date
  evaluatedOn : Date
  completeValidFiling : Option Date
  missingInformationAfterSecondRequest : Bool
  alreadyAssessedPenaltyForTransfer : Bool
  homeowner : Bool
  willful : Bool
  interveningBonaFidePurchaserOrLien : Bool
  noSpecialDateRule : Bool
  amountTransferred : Nat
  whole : Nat
  newBaseTaxes : Nat
  currentTaxes : Nat
  enrollment : Date
  currentRollApproved : Bool
  unsecured : Bool
  updatedAddress : Bool
  deedOrPcorAddress : Bool
  deriving Repr, ToJson, FromJson
def OwnershipCharge.numerator (x : OwnershipCharge) :=
  let base := if x.event.isSome then x.newBaseTaxes else x.currentTaxes
  base*x.amountTransferred
def OwnershipCharge.missing (x : OwnershipCharge) : RealEstateLaw.MissingStatement :=
  ⟨x.entityReport480_1or2,x.event,x.properWrittenRequest,x.evaluatedOn,x.completeValidFiling,
    x.missingInformationAfterSecondRequest,x.alreadyAssessedPenaltyForTransfer,x.numerator/x.whole,
    x.homeowner,x.willful,x.interveningBonaFidePurchaserOrLien,x.noSpecialDateRule⟩
-- Both statutory bounds are integer numbers of tenths of cents. Interpolate only the linear segment.
def transferChargeAmount (x : OwnershipCharge) : Rat :=
  let m := x.missing
  let cents := m.applicableProratedTaxCents
  let price := Title.penalty10ths m.entityReport480_1or2 m.homeowner m.willful
  let step := price (cents+1)-price cents
  ((price cents : Rat) + ((step*(x.numerator%x.whole) : Nat) : Rat)/x.whole)/10
def OwnershipCharge.verified (x : OwnershipCharge) :=
  x.amountTransferred>0 && x.amountTransferred≤x.whole && x.enrollment.valid &&
    (RealEstateLaw.filingConsequence "482" (.penalty x.missing)).isSome
inductive TransferCharge where | none | mayAdd | mustAdd
  deriving DecidableEq
def chargeTransfer (x : OwnershipCharge) : TransferCharge :=
  if x.required && x.verified then
    match Title.addOnce (RealEstateLaw.failureAt x.missing) with
    | .none => .none | .mayAdd _ => .mayAdd | .mustAdd _ => .mustAdd
  else .none
def chargeRows (src : String) (x : OwnershipCharge) : Plan RegionalEffect :=
  let m := x.missing
  let county := !m.entityReport480_1or2
  let fee := chargeTransfer x
  let assessed := fee != .none
  let address := if x.updatedAddress then "Most recent tax mailing address." else if x.deedOrPcorAddress
    then "Address on transfer document or PCOR." else "Any reasonably known address."
  let cost := fun b =>
    deadlineOptionRow (b && x.required && (m.properWrittenRequest.isSome || (!county && m.event.isSome))) (RealEstateLaw.timeLimit m) ++
    regionalRow (b && assessed) (if fee == .mayAdd then "Discretionary addition after second request." else "Mandatory addition.") ++
    measured (b && assessed) (transferChargeAmount x)
  let forced := assessed && m.interveningBonaFidePurchaserOrLien
  ⟨src,[cost county,regionalRow (county && x.required) address,
    cost (!county) ++ regionalRow (!county && assessed) "Replaces county statement penalty, including when no control or ownership change.",
    regionalRow true "One penalty per transfer regardless of repeat requests.",
    regionalRow assessed "Enroll as special assessment with same collection and delinquency provisions as roll taxes.",
    seek (x.required && !x.verified)
      "Verify transferred portion and effective request or extension dates." ++
      regionalRow (assessed && x.amountTransferred<x.whole) "Prorate to transferred share.",
    regionalRow (assessed && !forced && x.enrollment.month≤6) "May use unsecured or preparing roll." ++
      regionalRow (assessed && !forced && !x.currentRollApproved && x.enrollment.stamp>x.enrollment.year*10000+101)
        "Current roll requires tax collector approval.",
    regionalRow forced "Unsecured roll in defaulting transferee's name.",
    regionalRow (assessed && (forced || x.unsecured)) "Collector may immediately record 2191.3 certificate.",
    regionalRow assessed "Mail notice identifying all affected parcels. Identify affected property in county request." ++ regionalRow assessed address]⟩
def appealOwnershipRows (src : String) (q : RealEstateLaw.PetitionToAbate × Bool) : Plan RegionalEffect :=
  let x := q.1
  let a := RealEstateLaw.groundsForRelief x
  let entity := x.entityPenalty
  let auto := !entity && x.countyAutomaticResolution
  let regular := !entity && !auto
  let valid := (RealEstateLaw.filingConsequence "483" (.cancel x)).isSome
  let result := if valid then Title.abate a else .none
  let act := result == .must || (result == .may && q.2)
  let right := fun b => seek (b && !valid) "Check chronology of penalty and relief notices." ++
    dueOn (b && x.notice.valid) (California.Statute.plusDays 60 x.notice) ++
    regionalRow (b && result == .may) "Local equalization or appeals board may abate."
  let cancel := fun b => regionalRow (b && act) "Cancel or refund as erroneous tax."
  ⟨src,[right regular,cancel regular,right auto ++ regionalRow (auto && act) "Mandatory local abatement.",cancel auto,
    right entity,regionalRow (entity && result == .must) "Assessor must abate on timely dual notice of erroneous basis.",cancel entity]⟩
def buyerCharge : OwnershipCharge :=
  ⟨true,false,some ⟨2025,1,15⟩,some ⟨2025,2,3⟩,⟨2025,6,1⟩,none,false,false,true,false,true,true,
    1,3,900001,600000,⟨2025,6,2⟩,false,true,true,false⟩
theorem fractional_transfer_tax :
    transferChargeAmount buyerCharge = 900001/30 ∧
    transferChargeAmount {buyerCharge with newBaseTaxes := 15000001} = 500000 ∧
    chargeTransfer buyerCharge = .mustAdd ∧
    chargeTransfer {buyerCharge with alreadyAssessedPenaltyForTransfer := true} = .none := by decide +kernel
structure UnrecordedProject where
  sharedHousingTransferredWithoutDeeds : Bool
  homeownersEligibleDwellings : Bool
  writtenRequest : Option Date
  reportYear : Nat
  namesAddresses : Bool
  ownershipProofOrPreviouslyProvided : Bool
  numberedUnitAddresses : Bool
  acquisitionDateAndPrice : Bool
  filed : Option Date
  asOf : Date
  individualUnitsAsked : List OwnershipCharge
  deriving Repr, ToJson, FromJson
def unrecordedRows (src : String) (x : UnrecordedProject) : Plan RegionalEffect :=
  let due := Date.mk x.reportYear 2 1
  let needed := x.sharedHousingTransferredWithoutDeeds && x.homeownersEligibleDwellings &&
    x.writtenRequest.any (fun d => (Title.followingFebruary d).stamp≤due.stamp)
  let names := x.namesAddresses && x.ownershipProofOrPreviouslyProvided
  let complied := names && x.numberedUnitAddresses && x.acquisitionDateAndPrice && x.filed.any (fun d => d.stamp≤due.stamp)
  let missed := needed && !complied && x.asOf.stamp>due.stamp
  ⟨src,[dueOn needed due,parcelTest (needed && names),parcelTest (needed && x.numberedUnitAddresses),
    parcelTest (needed && x.acquisitionDateAndPrice),parcelTest x.homeownersEligibleDwellings,
    regionalRow missed "May request from each owner, tenant-shareholder or occupant. Instruct nonowners to forward.",
    regionalRow missed "Apply individual 482(a) penalty for each nonfiling owner or shareholder." ++
      x.individualUnitsAsked.flatMap (fun p => measured
        (missed && !p.missing.entityReport480_1or2 && chargeTransfer p != .none) (transferChargeAmount p))]⟩
end TaxLaw.StateProcedureLaw
