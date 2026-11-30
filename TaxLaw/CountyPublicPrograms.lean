import TaxLaw.DistrictOrdinance
namespace TaxLaw.StateProcedureLaw
open Lean CodeConstructionLaw
open California (Date)

inductive CommunityProject where
  | libraryProgramsOrOperations | libraryAcquisitionOrConstruction
  | recreationAcquisitionImprovementMaintenance | parkOrRecreationProgramsOrOperations
  | zooZoologicalFacilityOrRelatedPurpose | other
  deriving Repr, DecidableEq, ToJson, FromJson
structure CommunityFunding where
  ordinance : TaxOrdinance
  proposedTermMonths : Nat
  succeedingTerm : Bool
  another7285_5TaxForThesePurposes : Bool
  gov53720Election : Bool
  projects : List CommunityProject
  allRevenuesRestrictedToProjectsInCounty : Bool
  supportCountywidePrograms : Bool
  distributionOnlyToImplementingCitiesOrDistrictsInCounty : Bool
  libraries : Nat
  operatedAsOne : Bool
  publicJurisdictions : Nat
  openToGeneralPublic : Bool
  reportsUnderEducation18023 : Bool
  existingLibraryFunding : Nat
  continuingLibraryFunding : Nat
  fresnoSupervisorsEstablishedAuthority : Bool
  netOfRefunds : Nat
  deriving Repr, ToJson, FromJson
def authorizedCountyProgram (src : String) (q : CommunityFunding) :=
  let area := q.ordinance.district
  if src == "7286.55" then area == .county "San Joaquin"
  else if src == "7286.90" then area == .county "San Mateo"
  else if src == "7286.43" then match area with
     | .authority _ county => county == "Fresno" && q.fresnoSupervisorsEstablishedAuthority
     | _ => false
  else match area with | .county _ | .cityAndCounty _ => true | _ => false
def publicLibrary18023 (q : CommunityFunding) :=
  q.libraries > 0 && (q.libraries == 1 || q.operatedAsOne) && q.publicJurisdictions > 0 &&
    q.openToGeneralPublic && q.reportsUnderEducation18023
def localCommunityUse (src : String) (q : CommunityFunding) : Bool :=
  !q.projects.isEmpty && q.allRevenuesRestrictedToProjectsInCounty &&
  if src == "7286.43" then q.projects.all (· == .zooZoologicalFacilityOrRelatedPurpose)
  else if src == "7286.90" then q.distributionOnlyToImplementingCitiesOrDistrictsInCounty &&
    q.projects.all (fun item => [.recreationAcquisitionImprovementMaintenance,.parkOrRecreationProgramsOrOperations].contains item)
  else if src == "7286.55" then q.supportCountywidePrograms && q.projects.all (· == .libraryProgramsOrOperations)
  else publicLibrary18023 q && q.continuingLibraryFunding ≥ q.existingLibraryFunding &&
    q.projects.all (fun item => [.libraryProgramsOrOperations,.libraryAcquisitionOrConstruction].contains item)
def fundingPeriodAndRate (src : String) (q : CommunityFunding) : Bool :=
  let r := q.ordinance.ratePPM
  let months := q.proposedTermMonths
  if src == "7286.43" then r == 1000
  else if src == "7286.55" then r == 1250 && months > 0 && months ≤ 120
  else [1250,2500].contains r && months > 0 && (src == "7286.90" || months ≤ 192)
def communityBodyApproval (src : String) (q : CommunityFunding) :=
  let o := q.ordinance
  if src == "7286.43" || src == "7286.90" then districtBodyApproval o .twoThirds
  else o.otherApplicableBodyRule.any (districtBodyApproval o)
def countyElectorsApprove (src : String) (q : CommunityFunding) :=
  let o := q.ordinance
  let area := if src == "7286.43" then DistrictArea.county "Fresno" else o.district
  o.specificPurposes && districtBallot {o with district := area} .twoThirds &&
    (src == "7286.43" || q.gov53720Election)
def countyGrantForm (src : String) (o : TaxOrdinance) :=
  o.ratePPM == o.useRatePPM && !o.contraryToPart16 && withinDistrictLimit o &&
    (standardDistrictRate o.ratePPM || (src == "7286.43" && o.ratePPM == 1000))
def communityGrant (src : String) (q : CommunityFunding) :=
  let substitutes := src == "7286.59" || src == "7286.90"
  authorizedCountyProgram src q && communityBodyApproval src q && countyElectorsApprove src q &&
    fundingPeriodAndRate src q && countyGrantForm src q.ordinance && localCommunityUse src q &&
    (!substitutes || (!q.another7285_5TaxForThesePurposes && q.ordinance.describesExpenseProjects))
def communityRows (src : String) (q : CommunityFunding) : Plan Effect :=
  let area := authorizedCountyProgram src q
  let grant := communityGrant src q
  let o := q.ordinance
  let use := area && localCommunityUse src q
  let authority := [clause grant False (Effect.instruction "The local ordinance qualifies for this additional transactions and use tax authority."),
      clause grant False (.rate o.ratePPM 1000000),
      clause (area && ["7286.59","7286.90"].contains src) False
       (.instruction "Use in place of a §7285.5 tax for the same purposes.") ]
  let body := directRow (area && communityBodyApproval src q) "Governing board approved the proposed ordinance."
  let vote := directRow (area && countyElectorsApprove src q) "County voters met the specified approval requirement for the tax."
  let plan := directRow (area && o.describesExpenseProjects) "Include an expenditure plan identifying authorized purposes."
  let rate := [clause (area && fundingPeriodAndRate src q) False (Effect.rate o.ratePPM 1000000),
      clause (grant && (districtOperational o).isSome) False
        (.deadline (Procedure.months ((districtOperational o).getD o.scheduledStart) q.proposedTermMonths))]
  let form := directRow (area && countyGrantForm src o) "Part 1.6 and rate requirements apply."
  let next := directRow (grant && q.succeedingTerm) "New term separately satisfies conditions for extension."
  let rows := if src == "7286.43" then
    [authority ++ directRow (withinCounty o.district == "Fresno") "Supervisors may establish a special zoological authority.",
     body,vote,[clause use False (.instruction "Ordinance restricts all revenue net of refunds to zoos, zoological facilities and related purposes in Fresno County."),
                clause grant False (.cents q.netOfRefunds)]]
   else if src == "7286.55" then
    [authority,vote,rate,directRow use "Revenue solely for countywide library programs and operations.",next]
   else if src == "7286.59" then
    [authority,vote,plan,rate,
     directRow use "Use solely for county public library construction, acquisition, programs and operations, supplementing existing expenditures.",form,
     directRow (publicLibrary18023 q) "One qualifying public library or several operated as a single entity, open to the public with §18023 reporting.",next]
   else
    [authority,body ++ vote,plan ++ directRow (area && q.distributionOnlyToImplementingCitiesOrDistrictsInCounty)
      "The plan may distribute revenues to implementing cities or special districts within the county.",
     rate,directRow use "Use solely for park and recreation acquisition, improvements, maintenance, programs and operations throughout the county.",form,next]
  ⟨src,rows⟩
def communityLibrary : CommunityFunding :=
  ⟨districtMeasure (.county "San Joaquin") true,120,true,false,true,[.libraryProgramsOrOperations],
   true,true,true,2,true,1,true,true,50000,50000,false,110000⟩
def countyParks : CommunityFunding :=
  {communityLibrary with ordinance := districtMeasure (.county "San Mateo") true,projects := [.parkOrRecreationProgramsOrOperations]}
def countyZoology : CommunityFunding :=
  let base := districtMeasure (.authority "Zoo Authority" "Fresno") true
  {communityLibrary with
    ordinance := {base with electorate := .county "Fresno",ratePPM := 1000,useRatePPM := 1000},
    projects := [.zooZoologicalFacilityOrRelatedPurpose],fresnoSupervisorsEstablishedAuthority := true}
theorem community_periods_and_substitution :
    let q := {communityLibrary with proposedTermMonths := 192}
    communityGrant "7286.59" q ∧ !communityGrant "7286.59" {q with proposedTermMonths := 193} ∧
    !communityGrant "7286.55" q ∧ communityGrant "7286.55" communityLibrary ∧
    !communityGrant "7286.59" {q with continuingLibraryFunding := 49999} ∧
    communityGrant "7286.90" countyParks ∧ !communityGrant "7286.90" {countyParks with another7285_5TaxForThesePurposes := true} ∧
    communityGrant "7286.43" countyZoology := by decide +kernel
end TaxLaw.StateProcedureLaw
