import TaxLaw.DescriptionOrder
namespace TaxLaw.EscapeRoll
open SourceReading Procedure Merchants Lean
inductive Land where
 | federal (survey coordinates acreage : Bool)
 | grant (spanish exterior named subdivisionsAndAcreage : Bool)
 | city (cityNamed localLotAndBlock : Bool)
 | official (adopted IDs : Bool)
 | unofficial (furnishedByUserOwnerOrClaimant clearlyIdentifies identifiedFiled : Bool)
 | county (properlyIndexedReference deed recordedInCounty : Bool)
 | other (metesOrSufficient locality acresEstimated : Bool)
def describes : Land → Bool
 | .federal a b c | .unofficial a b c | .other a b c => a && b && c
 | .grant a b c d => a && (b || c) && d
 | .city a b | .official a b => a && b
 | .county a b c => a && (!b || c)
theorem tax_map_no_deed (ok : Bool) : describes (.county ok true false)=false := by simp [describes]
def barSplit (existingResidentialSubdivision recordedFinalOrParcel waivedParcel providedFinding : Bool) :=
 existingResidentialSubdivision && !(if waivedParcel then providedFinding else recordedFinalOrParcel)
theorem documented_waiver (r : Bool) : barSplit true r true false := rfl
def farmerAsset (vehicleCode agricultural ordinarySale : Bool) :=
 vehicleCode || (agricultural && !ordinarySale)
def chargeCounty (supplied application : Bool) (cost : Nat) := (!supplied && application,cost)
theorem agency_unchanged (x z : Bool) (v : Nat) : (chargeCounty x z v).2=v := rfl
def conflict (coveredOffice incompatiblePaid privateTaxAdviceBenefits authorizedFinding officer : Bool) :=
 let barred := coveredOffice && (incompatiblePaid || privateTaxAdviceBenefits)
 (barred,barred && authorizedFinding && officer,barred && authorizedFinding && !officer)
def roleDuty (t : String) := CivicProperty.institution t
def landDuty : Article "CA:321" :=
  ⟨roleDuty "Land must be legally described for tax purposes under this chapter."⟩
def byfederal : Article "CA:322" :=
  ⟨onFacts (fun q : Bool × Bool × Bool =>
    let (survey,coordinates,acreage) := q
    describes (.federal survey coordinates acreage))⟩
def bygrant : Article "CA:323" :=
  ⟨onFacts (fun q : Bool × Bool × Bool × Bool =>
    let (grant,boundaries,name,divisionsAndAcres) := q
    describes (.grant grant boundaries name divisionsAndAcres))⟩
def bycity : Article "CA:324" :=
  ⟨onFacts (fun q : Bool × Bool =>
    let (name,system) := q
    describes (.city name system))⟩
def byofficial : Article "CA:325" :=
  ⟨onFacts (fun q : Bool × Bool =>
    let (adopted,identifiers) := q
    describes (.official adopted identifiers))⟩
def byunofficial : Article "CA:326" :=
  ⟨onFacts (fun q : Bool × Bool × Bool =>
    let (furnished,sufficient,filed) := q
    describes (.unofficial furnished sufficient filed))⟩
def bycounty : Article "CA:327" :=
  ⟨onFacts (fun q : Bool × Bool × Bool =>
    let (indexed,deed,recorded) := q
    describes (.county indexed deed recorded))⟩
def byother : Article "CA:328" :=
  ⟨onFacts (fun q : Bool × Bool × Bool =>
    let (enough,locality,acreEstimate) := q
    describes (.other enough locality acreEstimate))⟩
def digital : Article "CA:327.1" :=
  ⟨onFacts (fun q : Bool × Bool =>
    let (majorityOrder,digitalRecorded) := q
    majorityOrder && digitalRecorded)⟩
def subdivide : Article "CA:327.5" :=
  ⟨onFacts (fun q : Bool × Bool × Bool × Bool =>
    let (residential,finalRecorded,waiver,proofGiven) := q
    barSplit residential finalRecorded waiver proofGiven)⟩
def uniform : Article "CA:410" :=
  ⟨roleDuty "Uniform assessment of agricultural implements is the statutory purpose."⟩
def inclusion : Article "CA:411" :=
  ⟨onFacts (fun q : Bool × Bool × Bool =>
    let (vehicleCode,agricultural,ordinarySale) := q
    farmerAsset vehicleCode agricultural ordinarySale)⟩
def localAgency : Article "CA:412" :=
  ⟨onFacts (fun q : String × String =>
    let (countyOfEquipment,office) := q
    countyOfEquipment==office)⟩
def valuationGuide : Article "CA:413" :=
  ⟨roleDuty "County assessor uses standards and guides to full cash value."⟩
def makeAndModel : Article "CA:414" :=
  ⟨direct (fun countyAssessorRequested : Bool => countyAssessorRequested)
    (fun _ => ["Make","Model","Year of manufacture"])⟩
def equipment : Article "CA:1251" :=
  ⟨roleDuty "Supervisors must furnish necessary books, forms, maps, room, furniture and stationery."⟩
def fallback : Article "CA:1252" :=
  ⟨onFacts (fun q : Bool × Bool × Nat =>
    let (countySupplied,assessorApplied,costs) := q
    (chargeCounty countySupplied assessorApplied costs).1)⟩
def generalFund : Article "CA:1253" :=
  ⟨onFacts (fun q : Bool × Bool × Nat =>
    let (countySupplied,assessorApplied,costs) := q
    (chargeCounty countySupplied assessorApplied costs).2)⟩
def format : Article "CA:1254" :=
  ⟨roleDuty "BOE prescribes forms and may require owner indexes, improvements and values in map books."⟩
def privateLand : Article "CA:1255" :=
  ⟨onFacts (fun q : Bool × Bool =>
    let (privateOwnedOrClaimedInCounty,legallyDescribedInMaps) := q
    privateOwnedOrClaimedInCounty && !legallyDescribedInMaps)⟩
def countyRequest : Article "CA:1256" :=
  ⟨roleDuty "On assessor request supervisors authorize and direct preparation or supervision of necessary maps and block books."⟩
def officerBond : Article "CA:1361" :=
  ⟨onFacts (fun q : Bool × Bool × Nat =>
    let (willfulFailureOrNeglect,causedMissedAssessment,lostTax) := q
    if willfulFailureOrNeglect && causedMissedAssessment then lostTax else 0)⟩
def taxpayerAffidavit : Article "CA:1362" :=
  ⟨onFacts (fun q : Bool × Bool × Bool =>
    let (taxpayer,knowledge,requiredAllegationAndBestDescription) := q
    taxpayer && knowledge && requiredAllegationAndBestDescription)⟩
def suit : Article "CA:1363" :=
  ⟨roleDuty "Following the affidavit, supervisors must direct district attorney to sue on bond for tax lost."⟩
def judgment : Article "CA:1364" :=
  ⟨roleDuty "Show unassessed value, enter judgment for taxes due and distribute recovery as redemption money."⟩
def employmentBar : Article "CA:1365" :=
  ⟨onFacts (fun q : Bool × Bool × Bool × Bool × Bool =>
    let (covered,incompatible,paidOrGiftsForPrivateTaxAdvice,appropriateFinding,assessor) := q
    conflict covered incompatible paidOrGiftsForPrivateTaxAdvice appropriateFinding assessor)⟩
def forfeit : Article "CA:1366" :=
  ⟨onFacts (fun q : Bool × Bool =>
    let (failedRoll,failedStatisticalStatement) := q
    if failedRoll || failedStatisticalStatement then 1000 else 0)⟩
def reportHomes : Article "CA:1367" :=
  ⟨onFacts (fun assessedValuesExemptHomes : List Nat => assessedValuesExemptHomes.sum)⟩
end TaxLaw.EscapeRoll
