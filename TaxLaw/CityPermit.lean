import TaxLaw.TaxingBodies
namespace TaxLaw.Levy
open SourceReading Procedure Merchants Lean
inductive Sonoma where
  | county | municipal | transportation
  deriving DecidableEq, Repr
def inSonoma (whereHere : Sonoma) : Power :=
  let who := match whereHere with
    | .county => "County of Sonoma" | .municipal => "City within Sonoma County"
    | .transportation => "Sonoma County Transportation Authority"
  { power who "Aggregate per issuer" 10000 ⟨2018,11,6⟩ (some ⟨2025,12,31⟩) false with
    typeOfLimit := .aggregateForThisIssuer,
    requiredSpecial := if whereHere == .transportation then some true else none }
def sonomaGrants : Article "CA:7292.8" :=
  ⟨onFacts (fun x : Sonoma × Ballot => relief (inSonoma x.1) x.2)⟩
theorem stacking (a : Sonoma) (x : Ballot) (h : x.ownPriorUnderSectionPPM + x.newPPM > 10000) :
    (relief (inSonoma a) x).withinGrant = false := (exceeds_grant _ x h).1
-- Index by statute as well as issuer to distinguish independent grants.
def schedules : List (String × Power) :=
  [ ("7292.8",inSonoma .county),("7292.8",inSonoma .municipal),("7292.8",inSonoma .transportation),
    ("7286.01",a7286_01),
    ("7286.03",a7286_03),
    ("7286.27",a7286_27),
    ("7287.11",a7287_11),
    ("7287.13",a7287_13),
    ("7287.15",a7287_15),
    ("7287.17",a7287_17),
    ("7287.18",a7287_18),
    ("7287.19",a7287_19),
    ("7287.20",a7287_20),
    ("7287.22",a7287_22),
    ("7287.24",a7287_24),
    ("7287.25",a7287_25),
    ("7287.26",a7287_26),
    ("7287.27",a7287_27),
    ("7287.28",a7287_28),
    ("7287.29",a7287_29),
    ("7287.30",a7287_30),
    ("7287.31",a7287_31),
    ("7292.2",a7292_2),
    ("7292.4",a7292_4),
    ("7292.42",a7292_42),
    ("7292.5",a7292_5),
    ("7292.9.1",a7292_9_1),
    ("7293",a7293),
    ("7294.1",a7294_1),
    ("7294.3",a7294_3),
    ("7294.5",a7294_5),
    ("7294.7",a7294_7),
    ("7295",a7295),
    ("7297",a7297),
    ("7299",a7299),
    ("7300",a7300),
    ("7300.3",a7300_3),
    ("7300.5",a7300_5) ]
structure Petition where
  sectionNumber : String
  proposal : Ballot
  individualIssuerPurposeAndAdoptionProcessReviewed : Bool
  deriving Repr, ToJson, FromJson
def for2025 (p : Petition) : Except String Relief := do
  let x := p.proposal
  let some (_,m) := schedules.find? (fun (n,y) => n == p.sectionNumber && y.issuer == x.issuer) |
    throw "Jurisdiction and local authorization must match."
  if !p.individualIssuerPurposeAndAdoptionProcessReviewed || !x.vote.valid ||
      x.vote.year > 2025 || civilDay x.vote < civilDay m.earliestBallotHere ||
      x.newPPM == 0 || x.ownPriorUnderSectionPPM > x.priorPPM ||
      (m.lastApprovalHere == some x.vote && p.sectionNumber != "7292.8") then
    throw "Verify the actor, applicable version, ballot cutoffs and restrictions for the 2025 period."
  return relief m x
def demand (s : String) (w : Power) (amount earlier : Nat) : Petition :=
  ⟨s,⟨w.issuer,true,true,⟨2025,11,4⟩,true,⟨4,5⟩,false,false,true,20000,earlier,amount⟩,true⟩
def santaClara (rate : Nat) := demand "7292.4" a7292_4 rate 0
def addSonoma (earlier : Nat) := demand "7292.8" (inSonoma .county) 7500 earlier
def countyLA (repeal : Bool) : Petition :=
  let m := demand "7286.01" a7286_01 5000 0
  { m with proposal := {m.proposal with vote := ⟨2024,11,5⟩, repealsH := repeal} }
structure ElectionOutcome where
  governingTwoThirds : Bool
  qualifiedMajority : Bool
  qualifiedTwoThirds : Bool
  permittedHere : Bool
  deriving Repr, DecidableEq, ToJson
def election (m : Measure) : Except String ElectionOutcome := do
  if !validCount m.governingAll || !validCount m.electorate || !m.qualifiedVotingInProperAreaAfterApproval then
    throw "Count all members and qualified votes cast in the correct taxing area, under the agency ballot route."
  return ⟨superVote m.governingAll,majority m.electorate,superVote m.electorate,usual m⟩
def cityVote (votes : Nat) (special : Bool) : Measure :=
  ⟨special,true,true,true,⟨4,5⟩,⟨votes,3000⟩,15000,5000,true⟩
end TaxLaw.Levy
