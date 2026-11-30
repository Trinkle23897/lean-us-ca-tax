import TaxLaw.ReliefDeferral
import TaxLaw.FranchiseRightsAdministration
namespace TaxLaw.StateProcedureLaw
open Lean CodeConstructionLaw
open California (Date)

inductive AffectedParcelKind where
  | realty | manufacturedHome | other
  deriving DecidableEq, Repr, ToJson, FromJson
inductive AssessedParcelPart where
  | parcel | newConstruction (completed : Date) | changeOfOwnership (on : Date)
  deriving Repr, ToJson, FromJson
structure DeclaredDisaster where
  county : String
  proclaimedByGovernorForThisDisaster : Bool
  countyOrdinance170 : Bool
  october1989EarthquakeOrAftershock : Bool
  ordinanceCoversQuakeAftershockAndFire : Bool
  firstOccurrence : Date
  lastOccurrence : Date
  deriving Repr, ToJson, FromJson
structure DisasterParcel where
  county : String
  kind : AffectedParcelKind
  assessedPart : AssessedParcelPart
  acquiredByClaimant : Date
  lastDamaged : Date
  causedByDisaster : Bool
  homeownersAtLastLienDate : Bool
  homeownersMarch1989 : Bool
  beforeDollars : Nat
  damageDollars : Nat
  deriving Repr, ToJson, FromJson
def declarationCovered (historical : Bool) (d : DeclaredDisaster) :=
  d.proclaimedByGovernorForThisDisaster &&
    (!historical || (d.october1989EarthquakeOrAftershock && d.firstOccurrence.year == 1989))
def ordinanceForDisaster (historical : Bool) (d : DeclaredDisaster) :=
  d.countyOrdinance170 && (!historical || d.ordinanceCoversQuakeAftershockAndFire)
def declaredCounty (historical : Bool) (d : DeclaredDisaster) :=
  declarationCovered historical d && ordinanceForDisaster historical d && !d.county.isEmpty
def acquisitionCutoff (historical : Bool) (d : DeclaredDisaster) :=
  if historical then 19891017 else d.lastOccurrence.stamp
def coveredParcelKind (historical : Bool) (d : DeclaredDisaster) (p : DisasterParcel) :=
  let limit := if historical then 19891017 else d.firstOccurrence.stamp
  p.kind != .other && match p.assessedPart with
    | .parcel => true
    | .newConstruction day | .changeOfOwnership day => day.valid && day.stamp < limit
def parcelDisasterDates (d : DeclaredDisaster) (p : DisasterParcel) :=
  [p.acquiredByClaimant,p.lastDamaged,d.firstOccurrence,d.lastOccurrence].all Date.valid &&
    d.firstOccurrence.stamp ≤ p.lastDamaged.stamp && p.lastDamaged.stamp ≤ d.lastOccurrence.stamp
def sameDamagedCounty (historical : Bool) (d : DeclaredDisaster) (p : DisasterParcel) :=
  declaredCounty historical d && d.county == p.county
def parcelDamageRecord (historical : Bool) (d : DeclaredDisaster) (p : DisasterParcel) : Parcel.Damaged :=
  ⟨sameDamagedCounty historical d p && parcelDisasterDates d p && p.causedByDisaster &&
      (!historical || p.lastDamaged.year == 1989),
   coveredParcelKind historical d p && p.acquiredByClaimant.stamp ≤ acquisitionCutoff historical d,
   if historical then p.homeownersMarch1989 else p.homeownersAtLastLienDate,
   p.lastDamaged,p.beforeDollars,p.damageDollars⟩
def substantialDeclaredDamage (historical : Bool) (r : Parcel.Damaged) :=
  r.parcelFMVBefore > 0 && (Parcel.substantial r ||
    (historical && r.receivedOrEligibleHomeownersMostRecentLien && r.parcelDamageDollars ≥ 5000))
def qualifiesAsDisasterParcel (historical : Bool) (d : DeclaredDisaster) (p : DisasterParcel) :=
  let r := parcelDamageRecord historical d p
  r.governorEmergencyForCountyAndDisasterAnd170Ordinance &&
    r.ownerAcquiredNotAfterLastDisasterAndEligibleKind && substantialDeclaredDamage historical r
theorem same_disaster_parcel_as_ordinary (d : DeclaredDisaster) (p : DisasterParcel) :
    qualifiesAsDisasterParcel false d p = Parcel.eligible194 (parcelDamageRecord false d p) := by
  simp [qualifiesAsDisasterParcel,substantialDeclaredDamage,Parcel.eligible194,Bool.and_assoc]

structure DisasterInstallment where
  disaster : DeclaredDisaster
  property : DisasterParcel
  claimantIsOwner : Bool
  regularCurrentYearOrFirstFY1989 : Bool
  supplementalCurrentOrFY1989 : Bool
  paidByImpound : Bool
  reassessmentClaim170 : Option Date
  reassessedOtherwise170 : Bool
  deferralFiledWithAssessor : Option Date
  -- 'approved' records the date the corrected bill was sent.
  decision : Parcel.Outcome
  correctedBillReceived : Option Date
  lackOfGoodFaithFoundAfterReassessment : Bool
  unpaidAsOf : Option Date
  deriving Repr, ToJson, FromJson
def nextDisasterInstallment (historical : Bool) (x : DisasterInstallment) : Date :=
  if historical then ⟨1989,12,10⟩ else Parcel.nextPay x.property.lastDamaged
def timelyDisasterClaim (historical : Bool) (x : DisasterInstallment) (day : Option Date) :=
  day.any (fun d => d.valid && x.disaster.firstOccurrence.stamp ≤ d.stamp &&
    d.stamp ≤ (nextDisasterInstallment historical x).stamp)
def disasterClaimFiled (historical : Bool) (x : DisasterInstallment) :=
  x.claimantIsOwner && qualifiesAsDisasterParcel historical x.disaster x.property &&
    (timelyDisasterClaim historical x x.reassessmentClaim170 || (!historical && x.reassessedOtherwise170)) &&
    timelyDisasterClaim historical x x.deferralFiledWithAssessor
def regularDisasterDeferral (historical : Bool) (x : DisasterInstallment) :=
  disasterClaimFiled historical x && x.regularCurrentYearOrFirstFY1989 && !x.paidByImpound
def disasterDefinitionsRows (src : String) (historical : Bool) (x : DisasterInstallment) : Plan Effect :=
  let d := x.disaster
  let p := x.property
  let eligible := qualifiesAsDisasterParcel historical d p
  let r := parcelDamageRecord historical d p
  let value := directRow (p.beforeDollars > 0) "Use full cash value or fair market value as defined by section 110."
  let claim := directRow (disasterClaimFiled historical x && (x.regularCurrentYearOrFirstFY1989 || x.supplementalCurrentOrFY1989))
     "Treat the owner's claim with or in addition to reassessment as a deferral claim. Apply the rules for the relevant roll."
  let damage := directRow (substantialDeclaredDamage historical r) "The property meets the substantial disaster damage threshold."
  let common := [
    directRow true "Apply the definitions of this chapter.",
    directRow (declaredCounty historical d) "The county is eligible.",
    directRow (declarationCovered historical d) "The Governor proclaimed the county for this disaster.",
    directRow (ordinanceForDisaster historical d) "The county has the required section 170 ordinance.",
    [clause eligible False (.instruction "The assessed realty or manufactured home qualifies."),
     clause (!parcelDisasterDates d p || p.beforeDollars == 0) False (.review "Check the damage, acquisition and disaster dates and parcel value.")],
    directRow (sameDamagedCounty historical d p) "The property lies in an eligible county.",
    directRow (r.governorEmergencyForCountyAndDisasterAnd170Ordinance && substantialDeclaredDamage historical r)
       "Substantial damage resulted from the proclaimed disaster.",
    directRow (p.acquiredByClaimant.valid && p.acquiredByClaimant.stamp > acquisitionCutoff historical d)
       "Exclude property acquired by the claimant after the statutory cutoff."]
  ⟨src,common ++ (if historical then [damage,value,claim] else
    [value,[clause eligible False (.deadline (nextDisasterInstallment false x))],claim,damage])⟩

def declaredExample (county : String) (day : Date) : DeclaredDisaster :=
  ⟨county,true,true,day.year == 1989,day.year == 1989,day,day⟩
def damagedHome (county : String) (day : Date) : DisasterParcel :=
  ⟨county,.realty,.parcel,⟨day.year-3,6,15⟩,day,true,true,true,200000,20000⟩
def octoberAftershock := declaredExample "San Francisco" ⟨1989,10,17⟩
def damagedInAftershock : DisasterParcel :=
  {damagedHome "San Francisco" ⟨1989,10,17⟩ with damageDollars := 5000}
theorem historical_damage_threshold_and_cutoff :
    qualifiesAsDisasterParcel true octoberAftershock damagedInAftershock ∧
    !qualifiesAsDisasterParcel false octoberAftershock damagedInAftershock ∧
    !qualifiesAsDisasterParcel true octoberAftershock
       {damagedInAftershock with acquiredByClaimant := ⟨1989,10,18⟩} ∧
    Parcel.nextPay ⟨2025,4,10⟩ = ⟨2025,12,10⟩ := by decide +kernel
end TaxLaw.StateProcedureLaw
