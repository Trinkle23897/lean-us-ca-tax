import TaxLaw.TransitBallots
namespace TaxLaw.Levy
open SourceReading Procedure Merchants Lean
def financed : Article "CA:7288.1" :=
  ⟨direct (fun countyIntentDistrictResolutionsReceived : Bool × Poll =>
     countyIntentDistrictResolutionsReceived.1 || majority countyIntentDistrictResolutionsReceived.2)
     (fun _ => "Local public finance authority shall be established")⟩
def representation (perDistrictSeats : List Nat) :=
  perDistrictSeats.sum == 5 && perDistrictSeats.all fun n =>
    if perDistrictSeats.length ≥ 5 then n ≤ 1 else n > 0
def directors : Article "CA:7288.2" :=
  ⟨onFacts (fun supervisorsSchoolsIncludingCountyOffice : Nat × List Nat =>
     supervisorsSchoolsIncludingCountyOffice.1 == 5 && representation supervisorsSchoolsIncludingCountyOffice.2)⟩
def collegeCount : Article "CA:7288.5" :=
  ⟨onFacts (fun distinctSchoolsAndCommunityCollegeDistricts : Nat × Nat =>
     distinctSchoolsAndCommunityCollegeDistricts.1+distinctSchoolsAndCommunityCollegeDistricts.2)⟩
structure Education where
  countyFormationAndFiveSupervisorsConfirmed : Bool
  districtSeatsIncludingCountyOfficeAndCollege : List Nat
  allocationPlanAndConformity : Bool
  countyDirectorsYes : Nat
  schoolDirectorsYes : Nat
  voters : Poll
  ratePPM : Nat
  electionRequested : Bool
  adopted : Date
  certification : Date
  cease6051And6201Point5 : Date
  deriving Repr, ToJson, FromJson
def matched (x : Education) :=
  x.countyDirectorsYes ≥ 3 && x.schoolDirectorsYes ≥ 3 &&
    x.countyDirectorsYes ≤ 5 && x.schoolDirectorsYes ≤ 5 &&
    superVote ⟨x.countyDirectorsYes+x.schoolDirectorsYes,10⟩
def authorityApproved (x : Education) := x.countyFormationAndFiveSupervisorsConfirmed &&
  representation x.districtSeatsIncludingCountyOfficeAndCollege &&
  x.ratePPM > 0 && x.ratePPM%2500 == 0 && matched x && x.allocationPlanAndConformity && superVote x.voters
def financingVote : Article "CA:7288.3" :=
  ⟨direct authorityApproved (fun x => ("Allocate among four specified purposes in plan",x.ratePPM))⟩
structure EducationOutcome where
  balancedBoardApproval : Bool
  approvalTestsMet : Bool
  requestedElectionFirst : Option Date
  requestedElectionLast : Option Date
  earliestQuarterFromCertificationAndCessation : Option Date
  deriving DecidableEq, ToJson, Repr
def laterDay (x y : Date) := if civilDay x > civilDay y then x else y
def floorYear (ceased : Date) := laterDay ⟨1993,1,1⟩ ceased
def advanceCalendar (x : Education) : EducationOutcome :=
  let vote := matched x
  let requested := vote && x.electionRequested
  let beginDay := Local.qNext (California.Statute.plusDays 90 x.certification)
  ⟨vote,authorityApproved x,
   if requested then some (California.Statute.plusDays 88 x.adopted) else none,
   if requested then some (California.Statute.plusDays 103 x.adopted) else none,
   if authorityApproved x then some (laterDay beginDay (Local.qOnAfter (floorYear x.cease6051And6201Point5))) else none⟩
def electionWindow : Article "CA:7288.4" := ⟨onFacts advanceCalendar⟩
def pairedEnd : Article "CA:7288.6" := ⟨onFacts floorYear⟩
theorem diverse_majority (x : Education) (yes : authorityApproved x) :
    x.countyDirectorsYes ≥ 3 ∧ x.schoolDirectorsYes ≥ 3 ∧
     x.countyDirectorsYes+x.schoolDirectorsYes ≥ 7 := by
  simp only [authorityApproved,matched,superVote,Bool.and_eq_true,decide_eq_true_eq] at yes
  omega
def schoolBoard (x : Education) : Except String EducationOutcome := do
  if !x.adopted.valid2025 || !x.certification.valid || !x.cease6051And6201Point5.valid ||
      !validCount x.voters || !representation x.districtSeatsIncludingCountyOfficeAndCollege ||
      civilDay x.certification < civilDay x.adopted + (if x.electionRequested then 88 else 0) ||
      x.countyDirectorsYes > 5 || x.schoolDirectorsYes > 5 then
    throw "Check representation, votes, adoption, certification and cessation. This is not a determination of the actual operative date."
  return advanceCalendar x
def representationTest (supervisors teachers : Nat) : Education :=
  ⟨true,[0,1,1,1,1,1],true,supervisors,teachers,⟨1200,1800⟩,2500,true,
    ⟨2025,2,2⟩,⟨2025,5,28⟩,⟨1994,1,1⟩⟩
end TaxLaw.Levy
