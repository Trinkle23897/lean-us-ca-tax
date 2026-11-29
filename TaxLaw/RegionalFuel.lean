import TaxLaw.TransportAccounts
namespace TaxLaw.FuelSale
open SourceReading Procedure Merchants Lean
def atLeastTwoThirds (yes votes : Nat) := votes>0 && yes≤votes && 2*votes≤3*yes
def strictMajority (yes votes : Nat) := yes≤votes && 2*yes>votes
structure CityConsent where
 cities : Nat
 allCities : Nat
 people : Nat
 incorporatedPeople : Nat
def doubleApproval (x : CityConsent) :=
 strictMajority x.cities x.allCities && strictMajority x.people x.incorporatedPeople
def inYear (a b : Date) :=
 a.valid && b.valid && (if a.stamp≤b.stamp then b.stamp≤(months a 12).stamp
    else a.stamp≤(months b 12).stamp)
def countySubmission (countyApproval majorityApproval : Date) (approval agreement : CityConsent)
 (countySigned statesCeiling : Bool) :=
 inYear countyApproval majorityApproval && doubleApproval approval && doubleApproval agreement &&
 countySigned && statesCeiling
theorem no_city_tie (x : CityConsent) (h : 2*x.cities=x.allCities) : doubleApproval x = false := by
 simp [doubleApproval,strictMajority,h]
/-- Separately enacted county rate. For CNG one unit here is 100 standard cubic feet. -/
def countyExcise (validVoteLocallyImposed aircraft vessel : Bool) (cents maxCents units : Nat) : Option Nat :=
 if !validVoteLocallyImposed || aircraft || vessel then some 0
 else if cents≤maxCents then some (cents*units) else none
def regional (approvedImposed soldHere7326 aircraft : Bool) (electionYear years saleYear mills gallons : Nat) : Option Nat :=
 if !approvedImposed || !soldHere7326 || aircraft then some 0
 else if years>20 || mills>100 then none
 else if electionYear < saleYear && saleYear≤electionYear+years then some (mills*gallons) else some 0
theorem no_aircraft_regional (x y : Bool) (e n z m g : Nat) :
 regional x y true e n z m g = some 0 := by simp [regional]
theorem no_vessel_county (x y : Bool) (r m u : Nat) :
 countyExcise x y true r m u = some 0 := by simp [countyExcise]
def localShare (minimumPercent : Nat) (p : Nat × Nat) := decide (p.1*minimumPercent ≤ p.2*100)
structure RegionalPlan where
 detailsCostsDurationFunding : Bool
 censusProjectedPopulationIncludesInterest : Bool
 allCounties20Year : List (Nat × Nat)
 allCountyFiveYearPeriods : List (Nat × Nat)
 compatiblePlansConsultationPriorities : Bool
 independentlyVerifiedAndReasonablyAvailable : Bool
 everyProjectMeetsOneListedNeed : Bool
 operatingAndMaintenanceSecured : Bool
def planOk (x : RegionalPlan) :=
 x.detailsCostsDurationFunding && x.censusProjectedPopulationIncludesInterest &&
 !x.allCounties20Year.isEmpty && !x.allCountyFiveYearPeriods.isEmpty &&
 x.allCounties20Year.all (localShare 95) && x.allCountyFiveYearPeriods.all (localShare 80) &&
 x.compatiblePlansConsultationPriorities && x.independentlyVerifiedAndReasonablyAvailable &&
 x.everyProjectMeetsOneListedNeed && x.operatingAndMaintenanceSecured
def definitions_8500 : Article "CA:8500" :=
  ⟨onFacts (fun contraryContext : Bool => !contraryContext)⟩
def region_8501 : Article "CA:8501" :=
  ⟨CivicProperty.institution "Metropolitan Transportation Commission. GC 66502 jurisdiction. Bonds include all types of indebtedness and securities."⟩
def regionalRate_8502 : Article "CA:8502" :=
  ⟨onFacts (fun q : Bool × Bool × Bool × Nat × Nat × Nat × Nat × Nat =>
    let (enacted,regionalFuelSale,aircraft,electionYear,years,saleYear,mills,gallons) := q
    regional enacted regionalFuelSale aircraft electionYear years saleYear mills gallons)⟩
def plan_8503 : Article "CA:8503" :=
  ⟨onFacts planOk⟩
def consolidatedBallot_8504 : Article "CA:8504" :=
  ⟨onFacts (fun q : Bool × Bool × Bool × Bool × Bool =>
    let (adopted,requested,alternativeSameElection,submittedConsolidatedSeparateAsRequired,approved) := q
    (adopted && requested && !alternativeSameElection,if submittedConsolidatedSeparateAsRequired then some (if approved then "tax" else "planning funds") else none))⟩
def county_8505 : Article "CA:8505" :=
  ⟨onFacts (fun q : Bool × Bool =>
    let (regionNecessaryMargin,onCountyBallot) := q
    regionNecessaryMargin && onCountyBallot)⟩
def contract_8506 : Article "CA:8506" :=
  ⟨onFacts (fun q : Bool × Nat × Nat =>
    let (audited,actualCost,actualPreparation) := q
    if audited then some (actualCost+actualPreparation) else none)⟩
def rules_8507 : Article "CA:8507" :=
  ⟨CivicProperty.institution "State Board of Equalization shall adopt regulations necessary to administer this tax."⟩
def rules_9504 : Article "CA:9504" :=
  ⟨rules_8507.rule⟩
def twoTransfers_8508 : Article "CA:8508" :=
  ⟨onFacts (fun q : Nat × Nat × Nat =>
    let (total,cost,quarterly) := q
    (total-cost,decide (quarterly≥2)))⟩
def expense_8509 : Article "CA:8509" :=
  ⟨onFacts (fun q : Bool × Bool × Bool × Nat × Nat =>
    let (inPlan,initialImplementation,laterAdmin,spent,annualNet) := q
    inPlan || initialImplementation || (laterAdmin && 100*spent≤annualNet))⟩
def sponsor_8510 : Article "CA:8510" :=
  ⟨onFacts (fun q : Bool × Bool =>
    let (complies,supplantsExistingDiscretionaryOperationsOrMaintenance) := q
    complies && !supplantsExistingDiscretionaryOperationsOrMaintenance)⟩
def oversight_8511 : Article "CA:8511" :=
  ⟨onFacts (fun q : Bool × Bool =>
    let (periodicPublicReview,citizenOversight) := q
    periodicPublicReview && citizenOversight)⟩
def amendPlan_8512 : Article "CA:8512" :=
  ⟨onFacts (fun q : Nat × Nat × Nat × Bool =>
    let (yes,votes,publicHearings,compliant) := q
    atLeastTwoThirds yes votes && publicHearings≥2 && compliant)⟩
def countyRate_9501 : Article "CA:9501" :=
  ⟨onFacts (fun q : Bool × Bool × Bool × Nat × Nat × Nat =>
    let (enacted,aircraft,vessel,cents,maxCents,statutoryUnits) := q
    countyExcise enacted aircraft vessel cents maxCents statutoryUnits)⟩
def localConsent_9502 : Article "CA:9502" :=
  ⟨onFacts (fun q : Date × Date × CityConsent × CityConsent × Bool × Bool × Bool =>
    let (county,cities,approval,agreement,signed,statesCeiling,approvedByElectors) := q
    let canSubmit := countySubmission county cities approval agreement signed statesCeiling
    (canSubmit, canSubmit && approvedByElectors))⟩
def valley_9502_5 : Article "CA:9502.5" :=
  ⟨onFacts (fun q : Bool × Nat × Nat × Nat × Nat =>
    let (losAngeles,valleyPopulation,countyPopulation,total,spentInValley) := q
    !losAngeles || (countyPopulation>0 && spentInValley*countyPopulation≥total*valleyPopulation))⟩
def contract_9503 : Article "CA:9503" :=
  ⟨onFacts (fun q : Nat × Nat =>
    let (cost,preparation) := q
    cost+preparation)⟩
def countyTransfers_9505 : Article "CA:9505" :=
  ⟨onFacts (fun q : Nat × Nat × Nat × Nat × Bool =>
    let (gross,cost,toCounty,toCities,agreement) := q
    (gross-cost,toCounty≥2 && toCities≥2 && agreement))⟩
def ordinance_9506 : Article "CA:9506" :=
  ⟨onFacts (fun q : Bool × Bool =>
    let (mirrorsParts2_3_31,substitutesCounty) := q
    mirrorsParts2_3_31 && substitutesCounty)⟩
def spend_9507 : Article "CA:9507" :=
  ⟨onFacts (fun authorizedByCaliforniaArticleXIX : Bool => authorizedByCaliforniaArticleXIX)⟩
end TaxLaw.FuelSale
