import TaxLaw.DistrictOrdinance
namespace TaxLaw.StateProcedureLaw
open Lean CodeConstructionLaw

def ceilingRow (q : TaxOrdinance) :=
  [clause True False (Effect.rate (combinedDistrictPPM q) 1000000),
   clause (withinDistrictLimit q) False (.instruction "Combined rate after adoption is within the county's 2% limit."),
   clause (!withinDistrictLimit q) False (.instruction "Without separate statutory authorization the proposed tax fails §7251.1.")]
def ordinaryTaxRows (src : String) (q : TaxOrdinance) : Plan Effect :=
  let city := ["7285.9","7285.91","7285.92"].contains src
  let special := src == "7285.5" || src == "7285.91"
  let applies := (if city then cityBody q.district else countyBody q.district) && q.specificPurposes == special
  let eligible := ordinaryDistrictLevy city special q
  let grant :=
     [clause eligible False (Effect.instruction "May levy, increase or extend this transactions and use tax in the approving area at the proposed rate."),
      clause eligible False (.rate q.ratePPM 1000000),
      clause (applies && !eligible) False (.instruction "This measure fails the requirements of the local government's statutory route.")]
  let vote :=
    directRow (applies && districtBodyApproval q .twoThirds && governmentBallot q)
      "At least two-thirds of all members approved the ordinance and the matching electorate subsequently met the required threshold."
  let plan := directRow (applies && q.describesExpenseProjects) "Ordinance specifies the expenditure projects."
  let form := directRow (applies && districtForm q && withinDistrictLimit q) "The rate and ordinance conform to Part 1.6."
  let rows := if src == "7285.5" then
     [grant,vote,form,plan,
      directRow (countyBody q.district) "The county is an authority under Government Code Chapter 1 commencing at §55800.",
      directRow eligible "Use revenues only for specific purposes within the approving area."]
    else if src == "7285.91" then [grant,vote,form,plan]
    else if src == "7285" || src == "7285.9" then
     [grant ++ vote ++ form ++ directRow eligible "General purpose measures require a majority of those voting and each tax requires separate adoption." ++
       directRow (eligible && !city) "Expend only for general purposes within the area whose electorate approved this tax."]
    else if src == "7285.92" then
     [directRow (cityBody q.district) "This authority supplements Chapters 2.6 through 2.99, §§7286.20 through 7286.80. City authority remains subject to §7251.1." ++ ceilingRow q]
    else [ceilingRow q]
  ⟨src,rows⟩

structure DistrictTerm where
  part16 : Bool
  word : String
  entity : Option DistrictArea
  enablingAuthority : Option String
  deriving Repr, ToJson, FromJson
def districtTermRows (src : String) (q : DistrictTerm) : Plan Effect :=
  let p := q.part16
  let district := p && q.entity.isSome && q.enablingAuthority.any (· != "")
  let row := if src == "7251" then directRow p "Transactions and Use Tax Law"
   else if src == "7252" then directRow district "The authorized city, county, city and county, or other governmental entity is a district."
   else [clause (p && q.word == "transaction") False (.instruction "Sale as in Part 1 commencing at §6001."),
         clause (p && q.word == "transactions") False (.instruction "Sales as in Part 1 commencing at §6001."),
         clause (p && q.word == "transactor") False (.instruction "Seller as in Part 1 commencing at §6001.")]
  ⟨src,[row]⟩
def districtTermExample : DistrictTerm := ⟨true,"transactor",some davisMeasure.district,some "§7285.9"⟩

structure DedicatedDistrict where
  ordinance : TaxOrdinance
  countyBoardEstablishedEducationAuthority : Bool
  exclusivelyPublicElementaryAndSecondaryInCounty : Bool
  increasesLocalStateFundingEntitlement : Bool
  otherwiseRequiredElectorateRule : Option VoteRule
  additionalRateWaiver : Bool
  publicUtilitiesCode100250Article9 : Bool
  deriving Repr, ToJson, FromJson
def sanMateoSchools (q : DedicatedDistrict) :=
  match q.ordinance.district with
  | .authority _ county => county == "San Mateo" && q.countyBoardEstablishedEducationAuthority
  | _ => false
def educationVoters (q : DedicatedDistrict) :=
  let o := q.ordinance
  districtBodyApproval o .twoThirds && o.specificPurposes && governmentBallot o &&
    q.otherwiseRequiredElectorateRule.all (districtBallot o)
def sanMateoLevy (q : DedicatedDistrict) :=
  let o := q.ordinance
  sanMateoSchools q && o.ratePPM == 5000 && educationVoters q &&
    q.exclusivelyPublicElementaryAndSecondaryInCounty && districtForm o &&
    (withinDistrictLimit o || q.additionalRateWaiver)
def dedicatedDistrictRows (src : String) (q : DedicatedDistrict) : Plan Effect :=
  let o := q.ordinance
  let grant := sanMateoLevy q
  let excess := min o.ratePPM (combinedDistrictPPM o - districtLimit)
  let vta := o.district == .authority "Santa Clara Valley Transportation Authority" "Santa Clara" &&
      o.ratePPM == 1250 && q.publicUtilitiesCode100250Article9 && districtForm o && withinDistrictLimit o
  let rows := if src == "7262.3" then
    [[clause vta False (Effect.instruction "Santa Clara Valley Transportation Authority may adopt the one-eighth percent ordinance under Part 1.6 and Public Utilities Code Article 9."),
      clause vta False (.rate 1250 1000000)]]
   else
    [[clause (withinCounty o.district == "San Mateo") False
       (.instruction "In addition to §7285.5 the San Mateo supervisors may establish an authority for public elementary and secondary education."),
      clause grant False (.instruction "The authority may impose a half-percent education tax."),
      clause grant False (.rate 5000 1000000)],
     directRow (sanMateoSchools q && educationVoters q) "Two-thirds of the authority board and applicable voter approvals.",
     [clause (sanMateoSchools q) False (.instruction "Dedicate all revenue solely to public elementary and secondary education within the county."),
      clause (grant && excess > 0) False (.rate excess 1000000),
      clause (grant && excess > 0 && q.increasesLocalStateFundingEntitlement) False
       (.instruction "Expenditure of the excess portion increasing a local education agency's state entitlement is forbidden.")],
     [clause grant False (.instruction "Conform to Part 1.6."),
      clause (sanMateoSchools q && !withinDistrictLimit o && !q.additionalRateWaiver) False
       (.review "Establish authority to exceed the combined limit in light of subdivision (a)(2) and (3).")],
     directRow grant "Exclude proceeds under Education Code §41202 and article XVI §8(b)(2) of the Constitution.",
     directRow grant "Supplement Education Code §§2558 and 42238 allocations without offset."]
  ⟨src,rows⟩
def schoolsMeasure : DedicatedDistrict :=
  let base := districtMeasure (.authority "School Support" "San Mateo") true
  ⟨{base with ratePPM := 5000,useRatePPM := 5000,otherCountedPPM := [[15000]]},true,true,false,none,false,false⟩
def vtaMeasure : DedicatedDistrict :=
  ⟨districtMeasure (.authority "Santa Clara Valley Transportation Authority" "Santa Clara") true,
    false,false,false,none,false,true⟩
theorem school_levy_requires_earmark :
    sanMateoLevy schoolsMeasure ∧
    !sanMateoLevy {schoolsMeasure with exclusivelyPublicElementaryAndSecondaryInCounty := false} ∧
    !sanMateoLevy {schoolsMeasure with otherwiseRequiredElectorateRule := some .unanimous} ∧
    !sanMateoLevy vtaMeasure := by decide +kernel
end TaxLaw.StateProcedureLaw
