import TaxLaw.WelfareCertificates

namespace TaxLaw.IncomeDeductionsLaw
open Lean CodeConstructionLaw

open California (Date)
inductive CivicSite where
  | cityHall | court | administration | custody | fire | park | golf | hospital | water
  | tollBridge | similar | oldAdditional | relatedEquipment | necessaryPossession | construction
  deriving Repr, DecidableEq, ToJson, FromJson

structure AgencyLease where
  claim : PropertyClearance
  kind : CivicSite
  firstLease : Date
  locatedWithin : Bool
  exempt23701fOrUOr501c4 : Bool
  nonprofitOnlyLeasesToRelieveGovernment : Bool
  eligibleGovernment : Bool
  exclusivePublicBenefit : Bool
  qualifies214ExceptDedication : Bool
  dedicatedOrFeeToPublicAtFirstTrigger : Bool
  articles214_01Timely : Bool
  intendsRentalAdmissionOrServiceRevenue : Bool
  unexemptPersonsPossessoryInterest : Bool
  beganBuilding : Option Date
  advertisedCompetitiveBid : Bool
  value : Nat
  deriving Repr, ToJson, FromJson

namespace AgencyLease
def original (q : AgencyLease) := q.firstLease.valid && q.firstLease.year<1969
def useful (q : AgencyLease) :=
  !q.intendsRentalAdmissionOrServiceRevenue || q.original || q.kind== .hospital || q.kind== .golf || q.kind== .water || q.kind== .tollBridge
def premises (q : AgencyLease) :=
  !q.unexemptPersonsPossessoryInterest && match q.kind with
  | .oldAdditional=>q.original
  | .construction=>q.beganBuilding.any (fun d=>d.valid && d.stamp≥19540301)
  | .necessaryPossession | .relatedEquipment=>true
  | _=>q.useful
def nonprofit (q : AgencyLease) :=
  q.exempt23701fOrUOr501c4 && q.nonprofitOnlyLeasesToRelieveGovernment &&
    q.claim.certificate.current && q.claim.filedCertificateWithAssessor
def competition (q : AgencyLease) :=
  q.beganBuilding.all (fun d=>d.valid && (d.year<1969 || q.advertisedCompetitiveBid))
def exempt (q : AgencyLease) :=
  q.firstLease.valid && q.firstLease.year≤q.claim.year && q.nonprofit && q.eligibleGovernment && q.exclusivePublicBenefit &&
    q.locatedWithin && q.premises && q.competition && q.qualifies214ExceptDedication &&
    q.dedicatedOrFeeToPublicAtFirstTrigger && q.articles214_01Timely && q.claim.fullClaim
def rows (q : AgencyLease) : List EstimateLine :=
  let i := fun k=>metTest (q.kind==k)
  let t := metTest
  [baseLine true (if q.exempt then q.value else 0),t (q.qualifies214ExceptDedication && q.dedicatedOrFeeToPublicAtFirstTrigger),
   t q.claim.fullClaim,t q.articles214_01Timely,t q.premises,t q.useful,i .cityHall,i .court,i .administration,
   i .custody,i .fire,t (q.kind== .park || q.kind== .golf),i .hospital,i .water,i .tollBridge,
   i .relatedEquipment,i .necessaryPossession,t (q.kind== .construction && q.premises),t q.useful,
   t q.unexemptPersonsPossessoryInterest,t q.nonprofit,t q.eligibleGovernment,
   taxLine q.exempt "Welfare exemption, including the procedures of §251.",
   t (!q.original),t q.original,t q.locatedWithin,t q.competition,t (q.claim.certificate.current && q.claim.filedCertificateWithAssessor)]
end AgencyLease

structure CharitableLeaseTerm where
  monthsAtGrant : Nat
  monthsAtTransfer : Option Nat
  ongoing : Bool
  exemptOperator : Bool
  exclusiveLowIncomeRentals : Bool
  lessor214 : Bool
  publicParkOnlyNoUserCharges : Bool
  qualifiedFoundationParkPurpose : Bool
  donatedLease : Bool
  ownsEntireByExpiry : Bool
  designatedLeaseAndConstitutionalUse : Bool
  nominalOption : Bool
  laterStartOrAmendment : Date
  allInformationDelivered : Option Date
  optionTermsChanged : Bool
  deriving Repr, ToJson, FromJson

namespace CharitableLeaseTerm
def rentals (p : CharitableLeaseTerm) :=
  CivicProperty.longHousing (p.monthsAtTransfer.getD p.monthsAtGrant) p.ongoing p.exemptOperator
    p.exclusiveLowIncomeRentals p.lessor214
def park (p : CharitableLeaseTerm) :=
  p.ongoing && p.monthsAtGrant≥420 && p.publicParkOnlyNoUserCharges &&
  p.qualifiedFoundationParkPurpose && p.donatedLease && p.ownsEntireByExpiry
def notice (p : CharitableLeaseTerm) : Bool × Bool :=
  let d := p.allInformationDelivered.getD p.laterStartOrAmendment
  ParcelClaims.leaseShortcut (p.designatedLeaseAndConstitutionalUse,p.nominalOption,
    civilDay d-civilDay p.laterStartOrAmendment,d.valid && p.allInformationDelivered.isSome &&
      p.laterStartOrAmendment.valid && p.laterStartOrAmendment.stamp≤d.stamp,p.optionTermsChanged)
def rentalRows (p : CharitableLeaseTerm) : List EstimateLine :=
  [taxLine p.rentals "Both fee and possessory interests exempt during term.",metTest p.exclusiveLowIncomeRentals]
def parkRows (p : CharitableLeaseTerm) : List EstimateLine :=
  [taxLine p.park "Exempt taxable interests used solely as a free public park.",
   metTest p.qualifiedFoundationParkPurpose,metTest (p.publicParkOnlyNoUserCharges && p.qualifiedFoundationParkPurpose),
   metTest p.donatedLease,metTest p.ownsEntireByExpiry]
def lessorRows (p : CharitableLeaseTerm) : List EstimateLine :=
  [taxLine true "Use prescribed forms and procedures.",metTest p.notice.1,
   metTest (p.designatedLeaseAndConstitutionalUse && p.nominalOption),
   taxLine p.notice.2 "No repeat filing until option terms change."]
end CharitableLeaseTerm

def parkRent (y : Nat) : AgencyLease :=
  ⟨renewedProperty false,.park,⟨y,12,31⟩,true,true,true,true,true,true,true,true,true,false,none,false,2000000⟩
def nonprofitTransfer (remaining : Nat) : CharitableLeaseTerm :=
  ⟨600,some remaining,true,true,true,false,false,false,false,false,true,true,
    ⟨2025,1,1⟩,some ⟨2025,5,1⟩,false⟩
theorem lease_term_and_character :
    (parkRent 1968).exempt=true ∧ (parkRent 1969).exempt=false ∧
    (nonprofitTransfer 420).rentals=true ∧ (nonprofitTransfer 419).rentals=false ∧
    (nonprofitTransfer 419).notice=(true,true) := by decide +kernel

end TaxLaw.IncomeDeductionsLaw
