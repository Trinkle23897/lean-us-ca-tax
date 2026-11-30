import TaxLaw.ExemptionComponents
import TaxLaw.HotelClearance

namespace TaxLaw.IncomeDeductionsLaw
open Lean CodeConstructionLaw

open California (Date)
open Levy

inductive OfficialGuest where
  | foreign | us | stateOrSubdivision | none
  deriving Repr, DecidableEq, ToJson, FromJson
inductive GovernmentPayment where
  | none | travelOrder | warrant | officialCard
  deriving Repr, DecidableEq, ToJson, FromJson

structure RoomBooking where
  invoice : Visit
  accompanied : Bool := false
  uncompensatedUse : Bool := false
  exchange : Bool := false
  employer : OfficialGuest := .none
  cityExemptsClass : Bool := false
  officialBusiness : Bool := false
  provided : GovernmentPayment := .none
  ordinanceAcceptsEvidence : Bool := false
  photoAndEmploymentProof : Bool := false
  requiredStandardFormSigned : Bool := false
  datedCopyRetained : Bool := false
  anotherExemptClass : Bool := false
  deriving Repr, ToJson, FromJson

namespace RoomBooking
def timeshare (b : RoomBooking) := match b.invoice.typeOfRoom with | .timeshare ..=>true | _=>false
def camp (b : RoomBooking) := match b.invoice.typeOfRoom with | .membershipCamp ..=>true | _=>false
def eligibleGuest (b : RoomBooking) :=
  (b.camp || b.timeshare) && guest b.accompanied b.uncompensatedUse b.exchange
def lodging (b : RoomBooking) :=
  match b.invoice.typeOfRoom with
  | .timeshare owner old=>Lodging.timeshare (owner || b.eligibleGuest) old
  | .membershipCamp owner=>.membershipCamp (owner || b.eligibleGuest)
  | k=>k
def proof (b : RoomBooking) :=
  b.ordinanceAcceptsEvidence && b.provided != .none && b.photoAndEmploymentProof && b.requiredStandardFormSigned
def government (b : RoomBooking) := b.employer != .none && b.cityExemptsClass && !mobile b.lodging
def asFiled (b : RoomBooking) : Visit :=
  { b.invoice with
    typeOfRoom:=b.lodging
    occupantExemptUnderOfficialBusinessElection:=(b.government && b.officialBusiness && b.proof) ||
      (b.anotherExemptClass && !mobile b.lodging)
    retainedCompliantDatedSignedStandardFormForGovernmentEmployee:=b.government && b.proof && b.datedCopyRetained }
def taxCents (b : RoomBooking) :=
  (occupy b.asFiled).toOption.map (·.localTaxCents)
def amount (b : RoomBooking) (isTrailer : Bool) :=
  let a := mobile b.lodging==isTrailer
  installmentLine (a && b.taxCents.isSome) (b.taxCents.getD 0) ++
    missingEstimate (a && b.taxCents.isNone) "Check local ordinance, actual days, special exemptions, food charges and rounding."
def rows (b : RoomBooking) : List EstimateLine :=
  let l := b.lodging
  let t := metTest
  let excluded := (b.timeshare || b.camp) && !coveredLodging l
  let g := fun e=> t (b.government && b.employer==e)
  let payment := fun p=>t (b.ordinanceAcceptsEvidence && b.provided==p)
  [b.amount false,t excluded,t (b.timeshare || b.camp),t b.timeshare,t b.camp,t b.eligibleGuest,
   t (b.eligibleGuest && b.accompanied),t (b.accompanied && b.timeshare),t (b.accompanied && b.camp),
   t (b.eligibleGuest && b.uncompensatedUse),t (b.eligibleGuest && b.exchange),
   t (coveredLodging l),t (l== .localGovernmentFacility),t excluded,t (l== .stateParkSite),
   t (match l with | .timeshare _ prior=>prior | _=>false),
   taxLine b.government "Create the standard form. Claimant signs under penalty of perjury.",
   g .foreign,g .us,g .stateOrSubdivision,t (b.ordinanceAcceptsEvidence && b.provided != .none),
   payment .travelOrder,payment .warrant,payment .officialCard,t b.proof,
   taxLine (stay b.asFiled).ownerPresumedNotLiableRebuttable "Rebuttable presumption for owner.",
   t b.anotherExemptClass]
def mobileRows (b : RoomBooking) : List EstimateLine :=
  [b.amount true,metTest (match b.lodging with | .mobilehome _ employed=>employed | _=>false)]
end RoomBooking

structure PledgedOccupancy where
  booking : RoomBooking
  cityLeviesAndAllowsFullCredit : Bool
  agencyAuthorized : Bool
  enactingClause : Bool
  adoptedSignedAndAttested : Date
  inPledgedArea : Bool
  bondsOutstanding : Bool
  whenOccupied : Date
  agencyPPM : Nat
  deriving Repr, ToJson, FromJson

namespace PledgedOccupancy
def starts (p : PledgedOccupancy) := Local.qNext (California.Statute.plusDays 180 p.adoptedSignedAndAttested)
def mayCollect (p : PledgedOccupancy) :=
  p.cityLeviesAndAllowsFullCredit && p.agencyAuthorized && p.enactingClause && p.inPledgedArea &&
  p.agencyPPM≤p.booking.invoice.ratePPM && p.adoptedSignedAndAttested.valid &&
  p.whenOccupied.valid && p.starts.stamp≤p.whenOccupied.stamp
def twoBills (p : PledgedOccupancy) : Option (Nat × Nat) := do
  let localBill ← p.booking.taxCents
  if !p.mayCollect then return (localBill,0)
  let v := rentBase p.booking.asFiled*p.agencyPPM
  guard (v%1000000==0)
  let agency := v/1000000
  return (localBill-agency,agency)
def rows (p : PledgedOccupancy) : List EstimateLine :=
  let b := p.twoBills
  let (a,c) := b.getD (0,0)
  [installmentLine b.isSome a ++ installmentLine b.isSome c ++ missingEstimate b.isNone "Verify both levies.",
   metTest p.enactingClause,metTest p.enactingClause,quarterDate p.adoptedSignedAndAttested.valid p.starts,
   metTest p.mayCollect,taxLine (p.inPledgedArea && p.bondsOutstanding) "Protected bond contract and continuing authorization."]
end PledgedOccupancy

def saleCollectionLines (x : HotelSale) : List EstimateLine :=
  let done := x.completedTransferPreSalePeriodRequestAndValidAsOfResolved
  let cert := certificate x.file
  let received := done && cert.isSome
  let (request,days,auditTime,issuedTime,insufficient) := match x.file with
    | .noRequest=>(false,0,none,none,false)
    | .authorityMissedDeadline=>(true,91,none,none,false)
    | .directIssue n _=>(true,n,none,none,false)
    | .audited n d m _=>(true,n,some d,some m,false)
    | .insufficient n d m=>(true,n,some d,some m,true)
  let a := afterSale x
  [metTest request,taxLine received "Administrative fee may cover issuing costs.",metTest (request && days≤90),
   metTest (received && auditTime.isNone),metTest auditTime.isSome,
   metTest (auditTime.any (·≤90) && issuedTime.any (·≤30) && !insufficient),
   metTest (insufficient && issuedTime.any (·≤30)),metTest (done && a.missedDeadlineProtectsBuyer),metTest received,
   installmentLine received (cert.getD 0),taxLine received "Specify validity period.",
   taxLine received "Conclusive as of the specified date.",
   installmentLine done a.purchaserLiabilityUnderSubdEHereCents,installmentLine done a.sellerContinuesOwingCents]

def roomExchange (old : Bool) : RoomBooking :=
  {invoice:=room 30 (.timeshare false old),exchange:=true}
def workerRent : RoomBooking :=
  {invoice:={room 30 (.mobilehome false true) with partOneFoodCents:=0}}
def agencyStay : PledgedOccupancy :=
  ⟨roomExchange true,true,true,true,⟨2010,1,2⟩,true,true,⟨2010,10,5⟩,30000⟩

theorem room_and_past_ordinance :
    (roomExchange false).taxCents=some 0 ∧ (roomExchange true).taxCents=some 60000 ∧
    workerRent.taxCents=some 0 ∧ agencyStay.twoBills=some (45000,15000) := by decide +kernel

end TaxLaw.IncomeDeductionsLaw
