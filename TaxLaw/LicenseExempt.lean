import TaxLaw.LicenseValue
namespace TaxLaw.LicenseFees
open SourceReading Procedure Merchants Lean
inductive Vehicle where
 | passenger | motorcycle | commercial (unladenPounds : Nat) | other
 deriving Repr, DecidableEq, FromJson,ToJson
def eligibleVehicle : Vehicle → Bool
 | .passenger | .motorcycle => true
 | .commercial w => w<8001
 | .other => false
inductive Service where
 | disabledUnder295_7 | formerAmericanPrisoner | veteranMedal | purpleHeart | other
 deriving Repr,DecidableEq,FromJson,ToJson
structure Veteran where
 vehicle : Vehicle
 forHireCompensationOrProfit : Bool
 ownsOneDesignated9105Vehicle : Bool
 survivingSpouse : Bool
 electedToRetainRelevantPlates : Bool
 reason : Service
 proofIfDemanded : Bool
 day : Date
 deriving Repr,FromJson,ToJson
def status (purple spouse : Bool) : Service → Bool
 | .disabledUnder295_7 => !spouse
 | .formerAmericanPrisoner | .veteranMedal => true
 | .purpleHeart => purple
 | .other => false
def qualifies (purple : Bool) (x : Veteran) :=
 eligibleVehicle x.vehicle && !x.forHireCompensationOrProfit && x.ownsOneDesignated9105Vehicle &&
 (!x.survivingSpouse || x.electedToRetainRelevantPlates) && status purple x.survivingSpouse x.reason
def version (later spouse : Bool) (x : Veteran) :=
 x.day.valid && x.day.year≥2023 && decide (x.day.year≥2027) == later && spouse == x.survivingSpouse
structure LicenseRelief where
 laterVersion : Bool
 eligible : Option Bool
 deriving Repr,DecidableEq,ToJson
def underVersion (later : Bool) (x : Veteran) : LicenseRelief :=
 ⟨later,if !qualifies later x then some false
        else if !x.survivingSpouse && !x.proofIfDemanded then none else some true⟩
def classify (x : Veteran) : Except String LicenseRelief :=
 if x.day.valid && x.day.year≥2023 then .ok (underVersion (x.day.year≥2027) x)
 else .error "Use a valid date from 2023 under the two captured versions."
def purple (later spouse : Bool) : Veteran :=
 ⟨.passenger,false,true,spouse,true,.purpleHeart,true,if later then ⟨2027,1,1⟩ else ⟨2026,12,31⟩⟩
theorem one_version (s : Bool) (v : Veteran) :
 ¬ (version true s v ∧ version false s v) := by simp [version]; grind
theorem earlier_medal (v : Veteran) (h : v.reason = .purpleHeart) :
 (underVersion false v).eligible = some false := by simp [underVersion,qualifies,status,h]
theorem no_paid_transport (x : Veteran) (after : Bool) (h : x.forHireCompensationOrProfit) :
 (underVersion after x).eligible = some false := by simp [underVersion,qualifies,h]
structure ServiceCoach where
 coveredOwnedPrincipalResidence : Bool
 veteranOrUnmarriedSurvivor : Bool
 blindOrLostTwoLimbs : Bool
 totallyDisabled : Bool
 serviceCaused : Bool
 residentOnEntry : Bool
 residentNov71972 : Bool
 residentJan11975 : Bool
 withinIncomeLimit : Bool
 marketInterest : Nat
def serviceExclusion (x : ServiceCoach) :=
 let residency := (x.blindOrLostTwoLimbs && (x.residentOnEntry || x.residentNov71972)) ||
                  (x.totallyDisabled && (x.residentOnEntry || x.residentJan11975))
 if x.coveredOwnedPrincipalResidence && x.veteranOrUnmarriedSurvivor && x.serviceCaused && residency
 then min x.marketInterest (if x.withinIncomeLimit then 30000 else 20000) else 0
theorem only_share (x : ServiceCoach) : serviceExclusion x ≤ x.marketInterest := by
 unfold serviceExclusion; grind
def ownership_10781 : Article "CA:10781" :=
  ⟨onFacts (fun q : Bool × Bool × Bool × Bool × Bool =>
    let (specifiedGovernmentOrForeignConsul,publicCorporation,publicNonprofitFire,onlyFire,onlyAmbulance) := q
    specifiedGovernmentOrForeignConsul || publicCorporation || publicNonprofitFire && (onlyFire || onlyAmbulance))⟩
def tribal_10781_1 : Article "CA:10781.1" :=
  ⟨onFacts (fun q : Bool × Bool × Bool =>
    let (federallyRecognizedOwner,exclusivelyInLands,_incidentalWithin) := q
    federallyRecognizedOwner && exclusivelyInLands)⟩
def publicUse_10782 : Article "CA:10782" :=
  ⟨onFacts (fun q : Bool × Nat × Bool × Bool × Bool × Bool =>
    let (publicLeaseOperated,consecutiveDays,schoolBusPrivate,compliantExclusivePupilService,qualifyingOwnerOrContract,impermissibleFeePassThrough) := q
    (publicLeaseOperated && consecutiveDays≥30) || (schoolBusPrivate && compliantExclusivePupilService && qualifyingOwnerOrContract && !impermissibleFeePassThrough))⟩
def prior_10783 : Article "CA:10783" :=
  ⟨direct (version false false) (underVersion false)⟩
def prior_10783_2 : Article "CA:10783.2" :=
  ⟨direct (version false true) (underVersion false)⟩
def after_10783 : Article "CA:10783" :=
  ⟨direct (version true false) (underVersion true)⟩
def after_10783_2 : Article "CA:10783.2" :=
  ⟨direct (version true true) (underVersion true)⟩
def foundation_10784 : Article "CA:10784" :=
  ⟨onFacts (fun q : Bool × Bool =>
    let (mobilehome,soldInstalled18551) := q
    let localAssessment := mobilehome && soldInstalled18551
    if localAssessment then some "No VLF. Subject to local property taxation." else none)⟩
def occupancy_10785 : Article "CA:10785" :=
  ⟨onFacts (fun q : Bool × Bool × Date =>
    let (newMobile,soldInstalled18613,d) := q
    let localAssessment := newMobile && soldInstalled18613 && d.valid && d.stamp≥19800701
    if localAssessment then some "No VLF. Subject to local property taxation." else none)⟩
def campus_10786 : Article "CA:10786" :=
  ⟨onFacts (fun q : Bool × Nat × Nat × Bool × Bool =>
    let (nonprofitCollegeOwner,students,acres,institutionFire,primarilyOwnRoads) := q
    nonprofitCollegeOwner && students≥5000 && acres≥5000 && institutionFire && primarilyOwnRoads)⟩
def airPatrol_10787 : Article "CA:10787" :=
  ⟨onFacts (fun q : Bool × Bool × Bool × Bool =>
    let (patrolOperates,federalTransfer,restrictedUse,requiredReturn) := q
    patrolOperates && federalTransfer && restrictedUse && requiredReturn)⟩
def serviceResidence_10788 : Article "CA:10788" :=
  ⟨onFacts serviceExclusion⟩
def specialized_10789 : Article "CA:10789" :=
  ⟨onFacts (fun q : Bool × Bool × Nat =>
    let (specifiedFederalPurchaseForService,designatedAgencyExclusivelyServes,otherActiveExemptionsB) := q
    specifiedFederalPurchaseForService || designatedAgencyExclusivelyServes && otherActiveExemptionsB<600)⟩
end TaxLaw.LicenseFees
