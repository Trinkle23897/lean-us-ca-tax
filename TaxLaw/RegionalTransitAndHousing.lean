import TaxLaw.AdministeringDistrictTax
namespace TaxLaw.StateProcedureLaw
open Lean CodeConstructionLaw
open California (Date)

structure HousingMeasureH where
  county : String
  measure : String
  ballot : Date
  otherRatesCountedInThisDistrict : List Nat
  transactionOn : Date
  deriving Repr, ToJson, FromJson
def declaredValidH (q : HousingMeasureH) :=
  q.county == "Los Angeles" && q.measure == "H" && q.ballot == ⟨2017,3,7⟩
-- Measure A replaced the collections under Measure H on April 1, 2025
-- (CDTFA, Explanation of Tax Rate Changes Operative April 1, 2025).
def collectsMeasureH (q : HousingMeasureH) :=
  declaredValidH q && q.transactionOn.valid && q.transactionOn.stamp ≥ 20171001 &&
   q.transactionOn.stamp < 20250401 && q.otherRatesCountedInThisDistrict.sum + 2500 ≤ districtLimit
def housingMeasureRows (src : String) (q : HousingMeasureH) : Plan Effect :=
  let law := declaredValidH q
  ⟨src,[directRow law "The Legislature declares existing law that Measure H is valid under §7285.5 and conforms to Part 1.6.",
    [clause law False (.instruction "Contract with Los Angeles County under §7270 for all administrative functions and collect from October 1, 2017 in districts with at least 0.25% room under the ceiling."),
     clause (collectsMeasureH q) False (.rate 2500 1000000),
     clause (law && q.transactionOn.valid && q.transactionOn.stamp ≥ 20250401) False
       (.instruction "Measure A replaced this levy starting April 1, 2025. Apply its own authority under §7286.01.")]]⟩
def finalMeasureHDay : HousingMeasureH := ⟨"Los Angeles","H",⟨2017,3,7⟩,[15000,2500],⟨2025,3,31⟩⟩
theorem housing_tax_follows_district_and_repeal :
    collectsMeasureH finalMeasureHDay ∧
    !collectsMeasureH {finalMeasureHDay with otherRatesCountedInThisDistrict := [18750]} ∧
    !collectsMeasureH {finalMeasureHDay with transactionOn := ⟨2025,4,1⟩} := by decide +kernel

structure CorridorVotes where
  supervisorsRule : VoteRule
  supervisorsVote : TaxVote
  countyProcedures : Bool
  transportationBoard : TaxVote
  electors : TaxVote
  deriving Repr, ToJson, FromJson
structure PeninsulaRail where
  jointPowersBoard6500 : Bool
  directors : TaxVote
  resolutionOnlyProposesRegionalRetailTax : Bool
  ratePPM : Nat
  useRatePPM : Nat
  inconsistentOtherPart16OrConstitutionTerm : Bool
  allNetProceedsToBoardForCaltrainOperatingOrCapital : Bool
  sanFranciscoAndMTA : CorridorVotes
  sanMateoAndTransitDistrict : CorridorVotes
  santaClaraAndVTA : CorridorVotes
  submittedToAllThreeCounties : Bool
  previousCountedPPM : List (List Nat)
  deriving Repr, ToJson, FromJson
def threeCorridorCounties (q : PeninsulaRail) :=
  [q.sanFranciscoAndMTA,q.sanMateoAndTransitDistrict,q.santaClaraAndVTA]
def threeBoardsAndAgencies (q : PeninsulaRail) :=
  (threeCorridorCounties q).all (fun c => c.countyProcedures &&
    meetsVote c.supervisorsRule c.supervisorsVote && meetsVote .majority c.transportationBoard)
def maySubmitCaltrain (q : PeninsulaRail) :=
  q.jointPowersBoard6500 && meetsVote .twoThirds q.directors && q.resolutionOnlyProposesRegionalRetailTax &&
    q.ratePPM > 0 && q.ratePPM ≤ 1250 && standardDistrictRate q.ratePPM && q.ratePPM == q.useRatePPM &&
    !q.inconsistentOtherPart16OrConstitutionTerm && q.allNetProceedsToBoardForCaltrainOperatingOrCapital &&
    threeBoardsAndAgencies q
def caltrainApproved (q : PeninsulaRail) :=
  let ballots := (threeCorridorCounties q).map (·.electors)
  maySubmitCaltrain q && q.submittedToAllThreeCounties &&
   ballots.all (fun b => b.affirmative ≤ b.total) &&
   meetsVote .twoThirds ⟨(ballots.map (·.affirmative)).sum,(ballots.map (·.total)).sum⟩
def peninsulaRows (src : String) (q : PeninsulaRail) : Plan Effect :=
  let approved := caltrainApproved q
  ⟨src,[
   directRow (maySubmitCaltrain q) "The Peninsula Corridor Joint Powers Board may submit its regional tax-only resolution. Net revenue is for its Caltrain capital and operating purposes.",
   directRow (threeBoardsAndAgencies q) "Each county approved by its procedures and SFMTA, San Mateo County Transit District and Santa Clara VTA each approved by governing-board majority.",
   [clause approved False (.instruction "Two-thirds of votes across the three counties together approves the measure."),
    clause approved False (.rate q.ratePPM 1000000)],
   directRow (approved && !decide (belowDistrictLimit q.previousCountedPPM q.ratePPM))
     "The board may impose the levy even where it takes the combined rate over §7251.1."]⟩
def caltrainMeasure : PeninsulaRail :=
  let localVote := fun n : Nat => CorridorVotes.mk .majority ⟨3,5⟩ true ⟨5,9⟩ ⟨n,100⟩
  ⟨true,⟨6,9⟩,true,1250,1250,false,true,localVote 50,localVote 65,localVote 85,true,[[20000]]⟩
theorem votes_pool_only_at_the_ballot :
    let q := caltrainMeasure
    caltrainApproved q ∧ !meetsVote .twoThirds q.sanFranciscoAndMTA.electors ∧
    !caltrainApproved {q with santaClaraAndVTA := {q.santaClaraAndVTA with electors := ⟨84,100⟩}} ∧
    !maySubmitCaltrain {q with sanFranciscoAndMTA := {q.sanFranciscoAndMTA with transportationBoard := ⟨4,9⟩}} :=
   by decide +kernel

inductive SolanoArea where
  | beniciaVallejo | beniciaVallejoPlusRural | fairfieldSuisun | fairfieldSuisunPlusRural
  deriving DecidableEq, Repr, ToJson, FromJson
def solanoAreas : SolanoArea → List String
  | .beniciaVallejo => ["Benicia","Vallejo"]
  | .beniciaVallejoPlusRural => ["Benicia","Vallejo","Entire unincorporated county"]
  | .fairfieldSuisun => ["Fairfield","Suisun"]
  | .fairfieldSuisunPlusRural => ["Fairfield","Suisun","Entire unincorporated county"]
structure SolanoMeasure where
  designatedConsistentWithPUC180000 : Bool
  selected : SolanoArea
  electorate : SolanoArea
  simultaneousTaxesUnderSection : List SolanoArea
  selectedOn : Date
  ordinance : TaxOrdinance
  spentInsideArea : Bool
  benefitsArea : Bool
  transportTransitInfrastructureOrServicesOnly : Bool
  existingAreaRevenue : Nat
  remainingOtherAreaRevenue : Nat
  deriving Repr, ToJson, FromJson
def duplicatedSolano (q : SolanoMeasure) :=
  q.simultaneousTaxesUnderSection.any (fun p => (solanoAreas p).any (solanoAreas q.selected).contains)
def solanoAgency := DistrictArea.authority "Solano Transportation Improvement Agency" "Solano"
def solanoPrerequisites (q : SolanoMeasure) :=
  let o := q.ordinance
  o.district == solanoAgency && q.designatedConsistentWithPUC180000 &&
    o.otherApplicableBodyRule.any (districtBodyApproval o) &&
    q.electorate == q.selected && o.specificPurposes && governmentBallot o &&
    districtForm o && withinDistrictLimit o && o.ratePPM ≤ 10000 &&
    q.selectedOn.valid && q.selectedOn.stamp < o.election.stamp && !duplicatedSolano q
def properTransitExpenditure (q : SolanoMeasure) :=
  (q.spentInsideArea || q.benefitsArea) && q.transportTransitInfrastructureOrServicesOnly &&
   q.remainingOtherAreaRevenue ≥ q.existingAreaRevenue
def solanoTransitRows (src : String) (q : SolanoMeasure) : Plan Effect :=
  let o := q.ordinance
  let authorized := solanoPrerequisites q
  let location (v : SolanoArea) := directRow (q.selected == v) "Proposed tax covers this statutory area."
  ⟨src,[
   [clause authorized False (.instruction "The designated Solano Transportation Improvement Agency may impose this rate on the selected area."),
    clause authorized False (.rate o.ratePPM 1000000)],
   location .beniciaVallejo,location .beniciaVallejoPlusRural,location .fairfieldSuisun,location .fairfieldSuisunPlusRural,
   directRow (duplicatedSolano q) "Prohibit a second tax under this section on any overlapping city or unincorporated area.",
   directRow authorized "Requirements of subdivision (b) satisfied.",
   directRow (o.otherApplicableBodyRule.any (districtBodyApproval o)) "Agency adopted an ordinance by the applicable vote.",
   directRow (q.electorate == q.selected && o.specificPurposes && governmentBallot o) "Electorate approved under Article XIII C.",
   directRow (districtForm o && withinDistrictLimit o) "Ordinance conforms to Part 1.6.",
   directRow (q.selectedOn.valid && o.election.valid && q.selectedOn.stamp < o.election.stamp)
      "Agency fixed the covered area before the vote.",
   [clause authorized False (.instruction "Use only within or for the benefit of this area on transportation and transit infrastructure or services."),
    clause (authorized && properTransitExpenditure q) False (.instruction "The proposed use and other revenue levels meet the spending tests.")],
   directRow authorized "Supplement other available area transportation and transit revenues. Do not supplant them."]⟩
def solanoPair : SolanoMeasure :=
   ⟨true,.beniciaVallejoPlusRural,.beniciaVallejoPlusRural,[.fairfieldSuisun],⟨2024,6,1⟩,
    districtMeasure solanoAgency true,false,true,true,350000,350000⟩
theorem solano_rural_overlap :
    solanoPrerequisites solanoPair ∧
    !solanoPrerequisites {solanoPair with simultaneousTaxesUnderSection := [.fairfieldSuisunPlusRural]} ∧
    properTransitExpenditure solanoPair ∧ !properTransitExpenditure {solanoPair with benefitsArea := false} :=
   by decide +kernel
end TaxLaw.StateProcedureLaw
