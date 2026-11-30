import TaxLaw.DistrictOrdinance
namespace TaxLaw.StateProcedureLaw
open Lean CodeConstructionLaw
open California (Date)

inductive GrantTerritory where
  | named (area : DistrictArea) | solanoCities | sonoma
  deriving Repr, ToJson, FromJson
def sonomaTransport := DistrictArea.authority "Sonoma County Transportation Authority" "Sonoma"
def eligibleTerritory (allowed : GrantTerritory) (actual : DistrictArea) : Bool :=
  match allowed with
  | .named area => area == actual
  | .solanoCities => cityBody actual && withinCounty actual == "Solano"
  | .sonoma => actual == .county "Sonoma" || actual == sonomaTransport ||
      (cityBody actual && withinCounty actual == "Sonoma")
inductive AuthorizedPurpose where
  | either | general | areaWide | housing | countyTransport | transportAndServices
  | sanMateoTransport | montereyServices | sanLuisCouncil | sonoma
  deriving Repr, DecidableEq, ToJson, FromJson
inductive MeasureProgram where
  | unhousedOrAtRisk | preventHomelessness | affordableHousing
  | transport | generalServices | other
  deriving Repr, DecidableEq, ToJson, FromJson
structure NamedGrant where
  authority : String
  territory : GrantTerritory
  purpose : AuthorizedPurpose
  ceilingPPM : Nat
  initiativePermitted : Bool
  initiativeSkipsBoard : Bool
  excludedFromLaterCap : Bool
  firstElection : Date
  lastElection : Option Date
  repealCheck : Option Date
  deriving Repr, ToJson, FromJson
structure NamedMeasure where
  ordinance : TaxOrdinance
  programs : List MeasureProgram
  programsThroughoutArea : Bool
  repealsMeasureHAtApproval : Bool
  otherTaxesUnderSameGrant : List Nat
  establishedByRequiredLaw : Bool
  bayTrafficActDiv12_5 : Bool
  existingTaxPUC103350b : Bool
  supportUnderPUC106060 : Bool
  approvedBeforeSameDayRepealCheck : Bool
  deriving Repr, ToJson, FromJson
def supportsNamedPrograms (p : NamedGrant) (m : NamedMeasure) : Bool :=
  let o := m.ordinance
  let transportOnly := !m.programs.isEmpty && m.programs.all (· == .transport)
  let transport := o.specificPurposes && m.programsThroughoutArea && transportOnly
  match p.purpose with
  | .either => true
  | .general => !o.specificPurposes
  | .areaWide => m.programsThroughoutArea
  | .housing => o.specificPurposes && !m.programs.isEmpty &&
       m.programs.all (fun x => [.unhousedOrAtRisk,.preventHomelessness,.affordableHousing].contains x)
  | .countyTransport => transport
  | .transportAndServices => m.programsThroughoutArea && m.programs.contains .transport &&
       m.programs.contains .generalServices && m.programs.all (fun x => x == .transport || x == .generalServices)
  | .sanMateoTransport => transport && m.bayTrafficActDiv12_5 && !m.existingTaxPUC103350b
  | .montereyServices => m.establishedByRequiredLaw && m.supportUnderPUC106060 && o.specificPurposes && transportOnly
  | .sanLuisCouncil => m.establishedByRequiredLaw
  | .sonoma => o.district != sonomaTransport || o.specificPurposes
def namedBodyVote (p : NamedGrant) (o : TaxOrdinance) : Bool :=
  if o.qualifiedInitiative && !p.initiativePermitted then false
  else if o.qualifiedInitiative && p.initiativeSkipsBoard then true
  else if p.purpose == .montereyServices then districtBodyApproval o .twoThirds
  else o.otherApplicableBodyRule.any (districtBodyApproval o)
def rateUnderGrant (p : NamedGrant) (m : NamedMeasure) :=
  let o := m.ordinance
  let previous := if p.purpose == .sonoma then m.otherTaxesUnderSameGrant.sum else 0
  if p.authority == "7292.5" then
    -- The *excess* above the ceiling is limited here, not the size of
    -- Alameda city's individual levy.
    decide (combinedDistrictPPM o ≤ districtLimit + p.ceilingPPM)
  else !withinDistrictLimit o && previous + o.ratePPM ≤ p.ceilingPPM
def electionUnderGrant (p : NamedGrant) (o : TaxOrdinance) :=
  o.election.valid && p.firstElection.stamp ≤ o.election.stamp &&
    p.lastElection.all (fun d => o.election.stamp ≤ d.stamp)
def approvedNamedMeasure (p : NamedGrant) (m : NamedMeasure) :=
  let o := m.ordinance
  eligibleTerritory p.territory o.district && supportsNamedPrograms p m && rateUnderGrant p m &&
    namedBodyVote p o && constitutionalBallot o && electionUnderGrant p o && districtForm o &&
    (p.purpose != .housing || m.repealsMeasureHAtApproval) &&
    (p.authority != "7293" || (o.scheduledStart.valid && o.scheduledStart.year ≥ 2015))

structure VoterAuthorizedException where
  measure : NamedMeasure
  asOf : Date
  previousApprovals : List NamedMeasure
  searchedAllApprovals : Bool
  legacyAlameda327AsAmended194PPM : Nat
  deriving Repr, ToJson, FromJson
def timelyLocalApproval (p : NamedGrant) (q : VoterAuthorizedException) (sameCity : Bool) (d : Date) :=
  (q.measure :: q.previousApprovals).any fun m =>
    let o := m.ordinance
    approvedNamedMeasure p m && o.election.stamp ≤ q.asOf.stamp &&
     (!sameCity || o.district == q.measure.ordinance.district) &&
     (o.election.stamp < d.stamp ||
       (o.election == d && (m.approvedBeforeSameDayRepealCheck || p.authority == "7294.3")))
def survivedLocalRepeal (p : NamedGrant) (q : VoterAuthorizedException) (sameCity : Bool) : Option Bool :=
  if !q.asOf.valid then none
  else match p.repealCheck with
  | none => some true
  | some d =>
    if q.asOf.stamp < d.stamp || timelyLocalApproval p q sameCity d then some true
    else if q.searchedAllApprovals then some false else none
def localLevyPermitted (p : NamedGrant) (q : VoterAuthorizedException) :=
  approvedNamedMeasure p q.measure && q.measure.ordinance.election.stamp ≤ q.asOf.stamp &&
    survivedLocalRepeal p q (p.authority == "7294.3") == some true
def excludedLocalRate (p : NamedGrant) (q : VoterAuthorizedException) :=
  if p.excludedFromLaterCap && localLevyPermitted p q then q.measure.ordinance.ratePPM else 0
def conditionalRepealRow (p : NamedGrant) (q : VoterAuthorizedException) :=
  let day := p.repealCheck
  let passed := day.any (fun d => d.stamp ≤ q.asOf.stamp)
  let alive := survivedLocalRepeal p q false
  [clause day.isSome False (Effect.instruction "At the statutory date, repeal the chapter unless a qualifying measure has been approved."),
   clause day.isSome False (.deadline (day.getD q.asOf)),
   clause (passed && alive == some true) False (.instruction "Timely voter approval avoids conditional repeal."),
   clause (alive == some false) False (.instruction "No qualifying approval by the test date. The chapter is repealed."),
   clause (passed && alive.isNone) False (.review "Check prior votes across the whole authorized area before finding repeal.")]
def localRepealRows (src : String) (p : NamedGrant) (q : VoterAuthorizedException) : Plan Effect :=
  ⟨src,[conditionalRepealRow p q]⟩
end TaxLaw.StateProcedureLaw
