import TaxLaw.JurisdictionExchange
namespace TaxLaw.Allot
open SourceReading Procedure Merchants Lean
inductive Plant where
  | substation (highSide operating : Nat)
  | generation (nameplateKilowatts : Nat)
  | transmission (volts : Nat)
  deriving Repr,ToJson,FromJson
def qualifiesPlant : Plant → Bool
  | .substation a b => decide (max a b ≥ 50000)
  | .generation n => decide (n ≥ 50000)
  | .transmission n => decide (n ≥ 200000)
structure Utility where
  publicUtilityBoeAssessed : Bool
  facility : Plant
  originalInService : Date
  fiscalStart : Nat
  oakley : Bool
  subsequentModificationOrEquivalentReplacement : Bool
  section100kOrl : Bool
  deriving Repr,ToJson,FromJson
def specialOak (p : Utility) := p.oakley && p.publicUtilityBoeAssessed && p.fiscalStart ≥ 2011 &&
    p.originalInService.stamp ≥ 20110101 && qualifiesPlant p.facility
def generalPlant (p : Utility) := p.publicUtilityBoeAssessed && p.fiscalStart ≥ 2007 &&
    p.originalInService.stamp ≥ 20070101 && !p.subsequentModificationOrEquivalentReplacement &&
    !p.section100kOrl && qualifiesPlant p.facility && !specialOak p
theorem alternative_only (p : Utility) (yes : specialOak p) : generalPlant p = false := by
  simp [generalPlant,yes]
theorem replacement_only (p : Utility) (yes : p.subsequentModificationOrEquivalentReplacement) :
    generalPlant p = false ∧ specialOak p = specialOak { p with subsequentModificationOrEquivalentReplacement := false } := by
  simp [generalPlant,yes,specialOak]
structure PowerTax where
  unit : Utility
  firstRateRevenues : Nat
  relevantCountySchoolAndDistrictPriority : Nat
  waterDistrictCount : Nat
  waterByCity : Bool
  allExternalPrioritiesExclusionsAndOverlapsResolved : Bool
  deriving Repr,ToJson,FromJson
structure Share where
  sectionNumber : String
  priority : Nat
  fire : Nat
  locality : Nat
  municipalWater : Nat
  eachQualifyingWaterDistrict : Nat
  numberDistricts : Nat
  deriving Repr,ToJson,DecidableEq
def remaining (q : PowerTax) := q.firstRateRevenues-q.relevantCountySchoolAndDistrictPriority
def oakleyShare (q : PowerTax) : Share :=
   let fire := q.firstRateRevenues/50
   ⟨"100.96",q.relevantCountySchoolAndDistrictPriority,fire,remaining q-fire,0,0,0⟩
def powerShare (q : PowerTax) : Share :=
   let waters := if q.waterByCity || q.waterDistrictCount > 0 then remaining q/10 else 0
   ⟨"100.95",q.relevantCountySchoolAndDistrictPriority,0,remaining q-waters,
    if q.waterByCity then waters else 0,waters/q.waterDistrictCount,q.waterDistrictCount⟩
def electric (q : PowerTax) : Except String (Option Share) := do
  if !q.allExternalPrioritiesExclusionsAndOverlapsResolved || !q.unit.originalInService.valid ||
    q.unit.originalInService.stamp ≥ (California.Date.mk (q.unit.fiscalStart+1) 7 1).stamp ||
    q.relevantCountySchoolAndDistrictPriority > q.firstRateRevenues then
    throw "Verify statutory category, applicable version, first-rate proceeds and prior or counterfactual allocations."
  if specialOak q.unit then
    if q.firstRateRevenues%50 != 0 || q.firstRateRevenues/50 > remaining q then
      throw "Verify East Contra Costa allocation and remaining balance."
    return some (oakleyShare q)
  if generalPlant q.unit then
    if (q.waterDistrictCount > 0 && q.waterByCity) ||
       (q.waterDistrictCount+ (if q.waterByCity then 1 else 0) > 0 &&
         remaining q%(10*max 1 q.waterDistrictCount) != 0) then
      throw "Verify water supply category and fractional shares."
    return some (powerShare q)
  return none
def publicPower : Article "CA:100.95" :=
   ⟨direct (fun z : PowerTax => generalPlant z.unit) electric⟩
def oakPower : Article "CA:100.96" :=
   ⟨direct (fun z : PowerTax => specialOak z.unit) electric⟩
def generating : Article "CA:100.9" :=
   ⟨direct (fun v : Nat × Bool × Bool × Bool =>
     let (fy,boeFacility,currentOwnerCertificate,otherThanFacilityOrLinearMultiCounty) := v
     fy ≥ 2003 && boeFacility && !currentOwnerCertificate && !otherThanFacilityOrLinearMultiCounty)
      (fun _ => "Assign wholly to situs county and rate area under §93")⟩
structure Power where
  applicableSplitHere : Option Share
  deriving Repr,ToJson,DecidableEq
def deliver (q : PowerTax) : Except String Power := (electric q).map Power.mk
def highVoltage (oak replacement : Bool) : PowerTax :=
  ⟨⟨true,.substation 50000 47000,⟨2015,6,2⟩,2025,oak,replacement,false⟩,
     1000000,700000,2,false,true⟩
end TaxLaw.Allot
