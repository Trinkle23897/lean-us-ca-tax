import TaxLaw.DistrictLimitExceptions
namespace TaxLaw.StateProcedureLaw
open Lean CodeConstructionLaw
open California (Date)
def localExceptionRows (src : String) (p : NamedGrant) (hasLocalRepealRow : Bool)
    (q : VoterAuthorizedException) : Plan Effect :=
  let m := q.measure
  let o := m.ordinance
  let inArea := eligibleTerritory p.territory o.district
  let areaAndUse := inArea && supportsNamedPrograms p m
  let permitted := localLevyPermitted p q
  let day := districtOperational o
  let exclusion := excludedLocalRate p q
  let authority (area : Bool) :=
    [clause (area && inArea) False (Effect.rate p.ceilingPPM 1000000),
     clause (area && permitted) False (.instruction "The named district may impose this tax under its special authority."),
     clause (area && permitted) False (.rate o.ratePPM 1000000),
     clause (area && permitted && day.isSome) False (.deadline (day.getD o.scheduledStart)),
     clause (area && inArea && !areaAndUse) False (.instruction "The programs or jurisdiction do not meet this grant's restrictions."),
     clause (area && inArea && !rateUnderGrant p m) False (.instruction "Rate does not qualify under this particular exception to the combined limit."),
     clause (area && permitted && day.isNone) False (.review "Check §§7265 and 7270 before implementation.")]
  let body := [clause (inArea && namedBodyVote p o) (o.qualifiedInitiative && p.initiativeSkipsBoard)
                      (.instruction "The proposing district body met its applicable voting requirement."),
       clause (inArea && o.qualifiedInitiative && p.initiativeSkipsBoard) False
                      (.instruction "This grant recognizes the citizens' initiative route without separate governing-board approval."),
       clause (inArea && o.qualifiedInitiative && !p.initiativePermitted) False
                      (.review "Check authority for an initiative outside this government ordinance route."),
       clause (inArea && o.qualifiedInitiative && p.initiativePermitted && !namedBodyVote p o) False
                      (.review "Resolve the express governing-body adoption requirement for this initiative."),
       clause (inArea && !o.qualifiedInitiative && p.purpose != .montereyServices && o.otherApplicableBodyRule.isNone) False
                      (.review "Determine the applicable vote of the ordinance-proposing body.")]
  let vote := [clause (inArea && constitutionalBallot o && electionUnderGrant p o) False
                       (.instruction "Submitted to and approved by the matching electorate under the applicable constitutional voting requirement."),
       clause (inArea && o.qualifiedInitiative && o.applicableInitiativeVote.isNone) False
                       (.review "Determine the voting threshold for this initiative."),
       clause inArea False (.deadline p.firstElection)]
  let form := directRow (inArea && districtForm o) "Conform to Part 1.6 apart from §7251.1."
  let omitRate := [clause (exclusion > 0) False
                    (.instruction "Do not count the rate imposed here toward the §7251.1 combined limit."),
                   clause (exclusion > 0) False (.rate exclusion 1000000)]
  let base := [authority true,body,vote,form]
  let rows := if src == "7286.01" then
      base ++ [directRow areaAndUse "Dedicate all proceeds to persons homeless or at risk, homelessness prevention or affordable housing.",
        directRow (permitted && m.repealsMeasureHAtApproval) "Repeal the March 7, 2017 Measure H tax upon electorate approval.",
        omitRate,directRow permitted "The Legislature intends robust oversight and accountability."]
    else if src == "7292.2" then
      base ++ [directRow inArea "Both the new rate and the specified prior county rate are outside the combined limit.",omitRate,
       [clause (inArea && q.legacyAlameda327AsAmended194PPM > 0) False
            (.instruction "Exclude the prior Alameda County levy under Chapter 327 of 2011 as amended by Chapter 194 of 2013."),
        clause (inArea && q.legacyAlameda327AsAmended194PPM > 0) False (.rate q.legacyAlameda327AsAmended194PPM 1000000)],
       directRow inArea "Subdivision (b) declares existing law."]
    else if src == "7292.5" then
      [authority true ++ directRow inArea "Alameda city general tax is limited to a combined ceiling of 2.5%.",
       body,vote,form,omitRate]
    else if src == "7292.8" then
      [authority (o.district == .county "Sonoma"),authority (cityBody o.district),authority (o.district == sonomaTransport),
       directRow inArea "Within this adopting government cap the combined rates under the grant at 1%. Transportation authority may levy only for specific purposes.",
       body,vote ++ [clause inArea False (.deadline ⟨2025,12,31⟩)],form,
       directRow inArea "Except for extending approval to before January 1, 2026 the amendment declares existing law."]
    else if src == "7293" then
      base ++ [directRow inArea "Impose the tax on or after January 1, 2015.",
               [clause (inArea && (districtStartFloor o).isSome) False
                 (.deadline ((districtStartFloor o).getD o.scheduledStart))],omitRate]
    else if src == "7294.3" then
      base ++ [omitRate,[clause inArea False (.deadline ⟨2029,1,1⟩),
        clause (inArea && survivedLocalRepeal p q true == some false) False (.instruction "City has no timely approval of its own. This grant is unavailable to it."),
        clause (inArea && (survivedLocalRepeal p q true).isNone) False (.review "Check approval by this particular city.")]]
    else if src == "7294.5" then
      [authority true,body,vote,[clause (inArea && electionUnderGrant p o) False
         (.instruction "Approved from January 1, 2026 through December 31, 2031.")],form,omitRate]
    else if src == "7295" then
      [authority true ++ directRow inArea "Countywide transportation tax must comply with the Bay Area County Traffic and Transportation Funding Act.",
       directRow (inArea && m.existingTaxPUC103350b) "The existing Public Utilities Code §103350(b) levy prevents use of this authority."]
    else if hasLocalRepealRow then base ++ [omitRate,conditionalRepealRow p q]
    else if p.excludedFromLaterCap then base ++ [omitRate] else base
  ⟨src,rows⟩
def localTaxExample (p : NamedGrant) (election : Date) : VoterAuthorizedException :=
  let area := match p.territory with
    | .named a => a
    | .solanoCities => .city "Fairfield" "Solano"
    | .sonoma => sonomaTransport
  let special := p.purpose != .general
  let first := firstDistrictQuarter election
  let o := {districtMeasure area special with
    otherCountedPPM := [[20000]], ratePPM := p.ceilingPPM, useRatePPM := p.ceilingPPM,
    proposalOn := Remedy.laterDate p.firstElection ⟨election.year,7,15⟩, election := election,
    scheduledStart := first, agreementSigned := some election}
  let program := if p.purpose == .housing then [MeasureProgram.affordableHousing,.preventHomelessness]
    else if p.purpose == .transportAndServices then [.transport,.generalServices] else [.transport]
  let main : NamedMeasure := ⟨o,program,true,true,[],true,true,false,true,false⟩
  ⟨main,first,[],true,0⟩
end TaxLaw.StateProcedureLaw
