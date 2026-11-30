import TaxLaw.MarketEntries
import TaxLaw.NonprofitUse
import TaxLaw.DutyProperty
import TaxLaw.ProtectedUses
import TaxLaw.ElectionContinuityForS

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (Resolution resolve permits prescribed_effect)
namespace PollingJson
deriving instance Repr, ToJson, FromJson for CivicProperty.Polling
end PollingJson

structure EducationalBroadcast where
  educationalTVTransmitter : Bool := false
  acceptsPaidAds : Bool := false
  licensedOperatingFM73C : Bool := false
  publicDonationsAndDues : Nat := 0
  operatingExpenses : Nat := 0
  deriving Repr, ToJson, FromJson

structure NurseryUse where
  minorsGroupLicensedOrPermit : Bool := false
  dayCareWorkingParents : Bool := false
  preschoolLearning : Bool := false
  parentAndMinorInstruction : Bool := false
  deriving Repr, ToJson, FromJson

structure PublicFireService where
  firstQualified : California.Date := ⟨2025,1,1⟩
  regularlyOrganized : Bool := false
  localOfficialRecognitionAndSupport : Bool := false
  fireOnlyLessenBurdens : Bool := false
  currentDesignatedExemption : Bool := false
  validClearance : Bool := false
  deriving Repr, ToJson, FromJson


structure CharityUseFacts where
  year : Nat := 2025
  onlyReligious : Bool := false
  churchOwnsAndOperates : Bool := false
  statutoryWorshipOrSchool : Bool := false
  collegiateOnly : Bool := false
  personaltyLeasedToChurchExclusive : Bool := false
  countyClerkActing : Bool := false
  usesPremisesForPolling : Bool := false
  veteransCharteredOrganization : Bool := false
  onlyCharitableBuildingAndNecessaryLand : Bool := false
  veteransConstitutionMet : Bool := false
  parking : Option CivicProperty.Parking := none
  poll : Option CivicProperty.Polling := none
  charity : Option WelfareLand.Nonprofit := none
  volunteers : Option PublicFireService := none
  nursery : Option NurseryUse := none
  broadcast : Option EducationalBroadcast := none
  deriving Repr, FromJson, ToJson

structure OrganizationConditions where
  parking : Option CivicProperty.Agreement
  religious : Bool
  religiousPersonalty : Bool
  offerFreePolling : Bool
  countyMustInsure : Bool
  welfareRequirementsMet : Bool
  fireQualifiedUse : Bool
  volunteerExempt : Bool
  veteranExclusiveUse : Bool
  veteranOrganizationExempt : Bool
  nurseryUse : Bool
  educationalTV : Bool
  educationalFM : Bool
  deriving Repr, DecidableEq, ToJson

def civicPropertyConditions (x : CharityUseFacts) : OrganizationConditions :=
  let church := CivicProperty.religiousPurpose x.onlyReligious x.churchOwnsAndOperates
    x.statutoryWorshipOrSchool x.collegiateOnly
  let leased := x.personaltyLeasedToChurchExclusive && (x.onlyReligious || (x.statutoryWorshipOrSchool && !x.collegiateOnly))
  let entitled := x.charity.any WelfareLand.primary
  let poll := x.poll.map fun z => if x.charity.isSome then {z with exempt214 := entitled} else z
  let lend := poll.any CivicProperty.mustLend
  let fire := x.volunteers.any fun q => q.firstQualified.valid && CivicProperty.volunteer
    q.regularlyOrganized q.firstQualified q.localOfficialRecognitionAndSupport q.fireOnlyLessenBurdens
    q.currentDesignatedExemption q.validClearance
  let groupUse := x.charity.any fun q => CivicProperty.veteranGroup x.veteransCharteredOrganization
    x.onlyCharitableBuildingAndNecessaryLand q.notForProfitIndependently q.noPrivateInurement
  let daycare := x.nursery.any fun q => q.minorsGroupLicensedOrPermit &&
    (q.dayCareWorkingParents || q.preschoolLearning || q.parentAndMinorInstruction)
  let tv := x.broadcast.any fun q => q.educationalTVTransmitter && !q.acceptsPaidAds &&
    q.operatingExpenses > 0 && q.operatingExpenses ≤ 4*q.publicDonationsAndDues
  { parking := x.parking.map (CivicProperty.park)
    religious := x.year ≥ 1977 && (church || (leased && x.year ≥ 1999))
    religiousPersonalty := leased && x.year ≥ 1999
    offerFreePolling := lend
    countyMustInsure := x.usesPremisesForPolling && poll.any (·.exempt214)
    welfareRequirementsMet := entitled
    fireQualifiedUse := fire
    volunteerExempt := fire && entitled
    veteranExclusiveUse := groupUse
    veteranOrganizationExempt := groupUse && x.veteransConstitutionMet && entitled
    nurseryUse := daycare
    educationalTV := tv
    educationalFM := x.broadcast.any (·.licensedOperatingFM73C) }

def applyCivicPropertyConditions (x : CharityUseFacts) := some (civicPropertyConditions x)
def nonprofitCenter : WelfareLand.Nonprofit :=
  { WelfareLand.hospitalExample with hospital := false, notForProfitIndependently := true }

def communityCenter (leadDays : Nat) : CharityUseFacts :=
  {charity := some nonprofitCenter, parking := some (CivicProperty.leased 500),
   poll := some ⟨true,true,60,true,some leadDays,true,false⟩,
   onlyReligious := true, personaltyLeasedToChurchExclusive := true}

def licensedVolunteers : CharityUseFacts :=
  {charity := some nonprofitCenter, volunteers := some ⟨⟨1969,1,1⟩,true,true,true,true,true⟩}

theorem use_and_lease_cutoffs :
    (civicPropertyConditions (communityCenter 44)).offerFreePolling = true ∧
    (civicPropertyConditions (communityCenter 45)).offerFreePolling = false ∧
    (civicPropertyConditions (communityCenter 45)).parking.map (·.ownerOwesOnBreach) = some 3210 ∧
    (civicPropertyConditions {parking := some (CivicProperty.leased 501)}).parking.map (·.exemptedThisYear) = some false := by decide +kernel

theorem qualifying_use_requires_other_tests :
    (civicPropertyConditions licensedVolunteers).volunteerExempt = true ∧
    (civicPropertyConditions {licensedVolunteers with charity := none}).volunteerExempt = false ∧
    (civicPropertyConditions {broadcast := some ⟨true,false,false,2500,10000⟩}).educationalTV = true := by decide +kernel
def communityUse207Rows (x : CharityUseFacts) : TradeRows :=
  let v := civicPropertyConditions x
  let ok (b : Bool) := traceIf b "Applicable"

  [[ok v.religious],
   [traceIf v.religious "Religious exemption"],
   [ok (x.year ≥ 1977)]]

def communityUse221Rows (x : CharityUseFacts) : TradeRows :=
  let v := civicPropertyConditions x
  let ok (b : Bool) := traceIf b "Applicable"

  [[ok v.nurseryUse],
   [ok (x.nursery.any (fun z => z.dayCareWorkingParents))],
   [ok (x.nursery.any (fun z => z.preschoolLearning))],
   [ok (x.nursery.any (fun z => z.parentAndMinorInstruction))]]

def communityUse206_1Rows (x : CharityUseFacts) : TradeRows :=
  let v := civicPropertyConditions x
  let ok (b : Bool) := traceIf b "Applicable"

  [[ok (v.parking.any (fun z => z.exemptedThisYear))],
   [ok x.parking.isSome],
   [ok (x.parking.any (fun z => z.necessaryReligiousParking))],
   [traceIf x.parking.isSome "Adjacency unnecessary"],
   [ok (x.parking.any (fun z => !z.otherCommercial && z.otherVehicleOrBicycleRevenue ≤ z.ordinaryNecessaryUpkeep))],
   [ok (x.parking.any (fun z => z.churchOwnsLand || CivicProperty.qualifyingParking z))],
   [ok (x.parking.any (fun z => !z.churchOwnsLand && z.members ≤ 500))],
   [ok (x.parking.any (fun z => !z.churchOwnsLand && z.exclusiveParkingLeaseAndUse))],
   [ok (x.parking.any (fun z => z.paysOrReimbursesTaxes))],
   [ok (x.parking.any (fun z => !z.churchOwnsLand && z.exclusiveParkingLeaseAndUse))],
   [cashProjection v.parking (fun z => z.ownerOwesOnBreach)]]

def communityUse207_1Rows (x : CharityUseFacts) : TradeRows :=
  let v := civicPropertyConditions x
  let ok (b : Bool) := traceIf b "Applicable"

  [[ok v.religiousPersonalty],
   [traceIf v.religiousPersonalty "Authority under Article XIII §2"]]

def communityUse213_5Rows (x : CharityUseFacts) : TradeRows :=
  let v := civicPropertyConditions x
  let ok (b : Bool) := traceIf b "Applicable"

  [[ok v.offerFreePolling],
   [ok x.countyClerkActing],
   [ok v.countyMustInsure],
   [traceIf v.countyMustInsure "Polling counts as exclusive exempt use"]]

def communityUse213_7Rows (x : CharityUseFacts) : TradeRows :=
  let v := civicPropertyConditions x
  let ok (b : Bool) := traceIf b "Applicable"

  [[ok v.volunteerExempt],
   [ok v.fireQualifiedUse],
   [ok (x.volunteers.any (fun z => z.validClearance))]]

def communityUse215_1Rows (x : CharityUseFacts) : TradeRows :=
  let v := civicPropertyConditions x
  let ok (b : Bool) := traceIf b "Applicable"

  [[ok v.veteranExclusiveUse],
   [ok v.veteranOrganizationExempt],
   [ok (x.charity.any (fun z => z.exemptionDeterminationAndFiledClearance))],
   [traceIf v.veteranOrganizationExempt "Veterans organization exemption"],
   [traceIf x.veteransCharteredOrganization "BOE administers except for duties assigned to county assessor"]]

def communityUse225_5Rows (x : CharityUseFacts) : TradeRows :=
  let v := civicPropertyConditions x
  let ok (b : Bool) := traceIf b "Applicable"

  [[ok v.educationalTV],
   [ok v.educationalFM]]

def civicPropertyRightsCalcRule (k : String) (x : CharityUseFacts) : Option (Resolution OrganizationConditions) := do
  guard (["CA:207@RTC207.19831201","CA:221@RTC221.19781112","CA:206.1@RTC206.1.199611693","CA:207.1@RTC207.1.19985915","CA:213.5@RTC213.5.1965873","CA:213.7@RTC213.7.200347110","CA:215.1@RTC215.1.20183755","CA:225.5@RTC225.5.1966121"].contains k)
  let r ← applyCivicPropertyConditions x
  return .onlyWhen true r r

theorem civicPropertyRightsCalc_exact (k : String) (x : CharityUseFacts) (r : OrganizationConditions) :
    resolve (civicPropertyRightsCalcRule k) x = some r ↔ permits (civicPropertyRightsCalcRule k) x r :=
  prescribed_effect _ _ _

inductive CivicPropertyRightsQuestion where
  | communityUse207 (facts : CharityUseFacts)
  | communityUse221 (facts : CharityUseFacts)
  | communityUse206_1 (facts : CharityUseFacts)
  | communityUse207_1 (facts : CharityUseFacts)
  | communityUse213_5 (facts : CharityUseFacts)
  | communityUse213_7 (facts : CharityUseFacts)
  | communityUse215_1 (facts : CharityUseFacts)
  | communityUse225_5 (facts : CharityUseFacts)
  deriving Repr, ToJson, FromJson

def civicPropertyRightsPlan : CivicPropertyRightsQuestion → Plan TradeEffect
  | .communityUse207 x => ⟨"CA:207@RTC207.19831201",communityUse207Rows x⟩
  | .communityUse221 x => ⟨"CA:221@RTC221.19781112",communityUse221Rows x⟩
  | .communityUse206_1 x => ⟨"CA:206.1@RTC206.1.199611693",communityUse206_1Rows x⟩
  | .communityUse207_1 x => ⟨"CA:207.1@RTC207.1.19985915",communityUse207_1Rows x⟩
  | .communityUse213_5 x => ⟨"CA:213.5@RTC213.5.1965873",communityUse213_5Rows x⟩
  | .communityUse213_7 x => ⟨"CA:213.7@RTC213.7.200347110",communityUse213_7Rows x⟩
  | .communityUse215_1 x => ⟨"CA:215.1@RTC215.1.20183755",communityUse215_1Rows x⟩
  | .communityUse225_5 x => ⟨"CA:225.5@RTC225.5.1966121",communityUse225_5Rows x⟩

abbrev civicPropertyRightsRule := readPlan civicPropertyRightsPlan
theorem civicPropertyRights_cases (k : String) (x : CivicPropertyRightsQuestion) (v : Judgments TradeEffect) :
    resolve (civicPropertyRightsRule k) x = some v ↔ permits (civicPropertyRightsRule k) x v :=
  prescribed_effect _ _ _

end TaxLaw.BusinessCreditsLaw
