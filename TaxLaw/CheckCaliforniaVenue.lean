import TaxLaw.CheckCaliforniaCalendarPowers

namespace TaxLaw.CheckCalifornia
open Lean StatutoryCheck

inductive Locality where
  | city | cityAndCounty | other
  deriving Repr, DecidableEq, ToJson, FromJson

structure CourtLocation where
  locality : Locality
  cityIdentifier : Nat
  attorneyGeneralOfficeCityIdentifiersAtThatTime : Option (List Nat)
  deriving Repr, ToJson, FromJson

def inOfficeCity (x : CourtLocation) :=
  x.locality != .other &&
    x.attorneyGeneralOfficeCityIdentifiersAtThatTime.any (·.contains x.cityIdentifier)

def officeLocation (x : CourtLocation) : Prop :=
  (x.locality = .city ∨ x.locality = .cityAndCounty) ∧
  ∃ ids, x.attorneyGeneralOfficeCityIdentifiersAtThatTime = some ids ∧ x.cityIdentifier ∈ ids

theorem inOfficeCity_agrees (x : CourtLocation) :
    inOfficeCity x = true ↔ officeLocation x := by
  cases k : x.locality <;> cases h : x.attorneyGeneralOfficeCityIdentifiersAtThatTime <;>
    simp [inOfficeCity,officeLocation,k,h]

structure VenueQuestion where
  actionAgainstFTB : Bool
  rtcSectionOfAction : Nat
  commenceAt : CourtLocation
  tryAt : CourtLocation
  deriving Repr, ToJson, FromJson

structure CityVenue where
  commencementMeetsCityRequirement : Bool
  trialMeetsCityRequirement : Bool
  bothMeet19388 : Bool
  deriving Repr, DecidableEq, ToJson

def venueEffect (x : VenueQuestion) : CityVenue :=
  let c := inOfficeCity x.commenceAt
  let t := inOfficeCity x.tryAt
  ⟨c,t,c && t⟩

def venueDescription (x : VenueQuestion) (w : CityVenue) : Prop :=
  (w.commencementMeetsCityRequirement = true ↔ officeLocation x.commenceAt) ∧
  (w.trialMeetsCityRequirement = true ↔ officeLocation x.tryAt) ∧
  (w.bothMeet19388 = true ↔ officeLocation x.tryAt ∧ officeLocation x.commenceAt)

def officeEvidence (x : CourtLocation) :=
  x.locality == .other || x.attorneyGeneralOfficeCityIdentifiersAtThatTime.isSome

def venueMissing := "Identify the Attorney General's office cities at commencement and at trial."

def cityRun (x : VenueQuestion) : Outcome CityVenue :=
  let n := x.rtcSectionOfAction
  recordWhen (x.actionAgainstFTB && 19381 ≤ n && n ≤ 19394 && n != 19386)
    (officeEvidence x.commenceAt && officeEvidence x.tryAt) venueMissing (venueEffect x)

def cityLaw (x : VenueQuestion) : Outcome CityVenue → Prop :=
  recordLaw (x.actionAgainstFTB ∧ x.rtcSectionOfAction ∈
    [19381,19382,19383,19384,19385,19387,19388,19389,19390,19391,19392,19393,19394])
    (officeEvidence x.tryAt ∧ officeEvidence x.commenceAt) venueMissing (venueDescription x)

theorem city_agrees (x : VenueQuestion) (y : Outcome CityVenue) : cityRun x = y ↔ cityLaw x y := by
  apply record_agrees
  · cases x.actionAgainstFTB <;> simp; omega
  · simp [and_comm]
  · rintro ⟨a,b,c⟩
    unfold venueEffect venueDescription
    rw [CityVenue.mk.injEq,bool_equivalence _ a,bool_equivalence _ b,bool_equivalence _ c]
    simp [inOfficeCity_agrees,and_comm]

def designatedCity : CourtLocation := ⟨.city,21,some [21,23]⟩
def refundVenue : Rule := rule cityLaw cityRun city_agrees ⟨true,19382,designatedCity,designatedCity⟩

theorem both_city_requirements :
    cityRun ⟨true,19381,designatedCity,{designatedCity with cityIdentifier := 24}⟩ =
      .ordinary ⟨true,false,false⟩ ∧
    cityRun ⟨true,19382,designatedCity,⟨.cityAndCounty,23,none⟩⟩ = .needs venueMissing ∧
    cityRun ⟨false,19382,designatedCity,designatedCity⟩ = .outside := by decide +kernel

end TaxLaw.CheckCalifornia
