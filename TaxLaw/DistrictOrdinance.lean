import TaxLaw.AdministrativeRefundAppeals
import TaxLaw.DistrictCode
namespace TaxLaw.StateProcedureLaw
open Lean CodeConstructionLaw
open California (Date)
open California.Statute (plusDays)

-- Integer millionths represent both percentage points and eighths of one
-- percent exactly. Include one row for each overlapping set of district
-- taxes after removing replaced, expired, or statutorily excluded rates.
abbrev districtLimit : Nat := 20000
def standardDistrictRate (ppm : Nat) := ppm > 0 && ppm % 1250 == 0
def largestOverlap (otherRates : List (List Nat)) :=
  otherRates.foldl (fun a row => max a row.sum) 0
abbrev belowDistrictLimit (otherRates : List (List Nat)) (newRate : Nat) :=
  largestOverlap otherRates + newRate ≤ districtLimit
theorem district_room_when_below_limit (others : List (List Nat)) (ppm : Nat)
    (within : largestOverlap others ≤ districtLimit) :
    belowDistrictLimit others ppm ↔ ppm ≤ districtLimit - largestOverlap others := by
  unfold belowDistrictLimit
  omega

inductive DistrictArea where
  | county (name : String) | unincorporated (county : String)
  | city (name county : String) | cityAndCounty (name : String)
  | authority (name county : String)
  deriving DecidableEq, Repr, ToJson, FromJson
def countyBody : DistrictArea → Bool
  | .county _ | .unincorporated _ | .cityAndCounty _ => true
  | _ => false
def cityBody : DistrictArea → Bool
  | .city .. | .cityAndCounty _ => true
  | _ => false
def withinCounty : DistrictArea → String
  | .city _ k | .authority _ k | .county k | .unincorporated k | .cityAndCounty k => k
inductive VoteRule where
  | majority | twoThirds | unanimous | fraction (minimum denominator : Nat) (strict : Bool)
  deriving Repr, ToJson, FromJson
structure TaxVote where
  affirmative : Nat
  total : Nat
  deriving Repr, ToJson, FromJson
def meetsVote (rule : VoteRule) (v : TaxVote) : Bool :=
  let yes := v.affirmative
  let n := v.total
  n > 0 && yes ≤ n &&
   match rule with
   | .majority => 2*yes > n
   | .twoThirds => 3*yes ≥ 2*n
   | .unanimous => yes == n
   | .fraction a b strict =>
     a > 0 && b ≥ a && (if strict then b*yes > a*n else b*yes ≥ a*n)
def quarterNumber (d : Date) := d.year*4 + (d.month-1)/3
def quarterStart (q : Nat) : Date := ⟨q/4,3*(q%4)+1,1⟩
def nextQuarterAfter (d : Date) := quarterStart (quarterNumber d + 1)
def firstDistrictQuarter := Local.threshold110

structure TaxOrdinance where
  district : DistrictArea
  electorate : DistrictArea
  ratePPM : Nat
  useRatePPM : Nat
  otherCountedPPM : List (List Nat)
  proposalOn : Date
  proposedByDistrictBody : Bool
  bodyVoteOfAllMembers : TaxVote
  otherApplicableBodyRule : Option VoteRule
  qualifiedInitiative : Bool
  applicableInitiativeVote : Option VoteRule
  submittedToElectorate : Bool
  election : Date
  qualifiedVotesCast : TaxVote
  regularGoverningElection : Bool
  emergencyDeclaredUnanimously : Bool
  specificPurposes : Bool
  describesExpenseProjects : Bool
  contraryToPart16 : Bool
  scheduledStart : Date
  agreementSigned : Option Date
  -- The adopted ordinance is distinct from the proposal. None records
  -- adoption on the day of the election, the historical usual practice.
  adoptedIfDifferent : Option Date := none
  deriving Repr, ToJson, FromJson
def combinedDistrictPPM (q : TaxOrdinance) := largestOverlap q.otherCountedPPM + q.ratePPM
def withinDistrictLimit (q : TaxOrdinance) := decide (belowDistrictLimit q.otherCountedPPM q.ratePPM)
def districtForm (q : TaxOrdinance) :=
  standardDistrictRate q.ratePPM && q.useRatePPM == q.ratePPM && !q.contraryToPart16
def proposalPrecedesVote (q : TaxOrdinance) :=
  q.election.valid && q.proposalOn.valid && q.proposalOn.stamp ≤ q.election.stamp
def districtBodyApproval (q : TaxOrdinance) (rule : VoteRule) :=
  q.proposedByDistrictBody && q.proposalOn.valid && meetsVote rule q.bodyVoteOfAllMembers
def districtBallot (q : TaxOrdinance) (rule : VoteRule) :=
  q.submittedToElectorate && q.electorate == q.district && proposalPrecedesVote q &&
    meetsVote rule q.qualifiedVotesCast
def governmentBallot (q : TaxOrdinance) :=
  if q.specificPurposes then districtBallot q .twoThirds else
   (q.regularGoverningElection || q.emergencyDeclaredUnanimously) && districtBallot q .majority
def constitutionalBallot (q : TaxOrdinance) :=
  if q.qualifiedInitiative then
    q.applicableInitiativeVote.any (districtBallot q) && districtBallot q .majority
  else governmentBallot q
def districtStartFloor (q : TaxOrdinance) : Option Date := do
  let d := q.adoptedIfDifferent.getD q.election
  guard (q.election.valid && d.valid && q.scheduledStart.valid)
  let old := firstDistrictQuarter d
  let current := firstDistrictQuarter q.election
  let floor := if q.election.year ≥ 2026 then current
    else if q.scheduledStart.year < 2026 then old
    else Remedy.laterDate old current
  return Remedy.laterDate floor (nextQuarterAfter (Remedy.laterDate d q.election))
def crossesCalendarAmendment (q : TaxOrdinance) :=
  let d := q.adoptedIfDifferent.getD q.election
  q.election.year < 2026 && q.scheduledStart.year ≥ 2026 && firstDistrictQuarter d != firstDistrictQuarter q.election
def validDistrictStart (q : TaxOrdinance) :=
  let day := q.scheduledStart
  quarterStart (quarterNumber day) == day && (districtStartFloor q).any (fun first => first.stamp ≤ day.stamp)
def districtOperational (q : TaxOrdinance) : Option Date := do
  guard (validDistrictStart q)
  let contract ← q.agreementSigned
  guard contract.valid
  if contract.stamp < q.scheduledStart.stamp then return q.scheduledStart
  return nextQuarterAfter contract
def ordinaryDistrictLevy (city special : Bool) (q : TaxOrdinance) :=
  let territorial := if city then cityBody q.district else countyBody q.district
  territorial && q.specificPurposes == special && districtBodyApproval q .twoThirds &&
    governmentBallot q && districtForm q && withinDistrictLimit q &&
    (!special || q.describesExpenseProjects)
def districtMeasure (district : DistrictArea) (special : Bool) : TaxOrdinance :=
  ⟨district,district,1250,1250,[[17500],[10000,8750]],⟨2024,7,15⟩,true,⟨4,5⟩,some .twoThirds,
   false,none,true,⟨2024,11,5⟩,⟨100,150⟩,true,false,special,special,false,⟨2025,4,1⟩,some ⟨2025,2,20⟩,none⟩
def ruralTax := districtMeasure (.unincorporated "Yolo") true
def davisMeasure := districtMeasure (.city "Davis" "Yolo") false
theorem district_thresholds :
    ordinaryDistrictLevy false true ruralTax ∧
    !ordinaryDistrictLevy false true {ruralTax with electorate := .county "Yolo"} ∧
    !ordinaryDistrictLevy false true {ruralTax with qualifiedVotesCast := ⟨99,150⟩} ∧
    ordinaryDistrictLevy true false {davisMeasure with qualifiedVotesCast := ⟨76,150⟩} ∧
    !ordinaryDistrictLevy true false {davisMeasure with qualifiedVotesCast := ⟨75,150⟩} ∧
    !withinDistrictLimit {ruralTax with ratePPM := 2500} ∧
    !standardDistrictRate 1200 := by decide +kernel
theorem quarter_must_follow_day_110 :
    firstDistrictQuarter ⟨2024,12,11⟩ = ⟨2025,4,1⟩ ∧
    firstDistrictQuarter ⟨2024,12,12⟩ = ⟨2025,7,1⟩ ∧
    districtOperational ruralTax = some ⟨2025,4,1⟩ ∧
    districtOperational {ruralTax with agreementSigned := some ⟨2025,4,1⟩} = some ⟨2025,7,1⟩ :=
   by decide +kernel
def summerDistrict (year : Nat) : TaxOrdinance :=
  {ruralTax with
    proposalOn := ⟨year,3,12⟩,adoptedIfDifferent := some ⟨year,3,12⟩,
    election := ⟨year,5,6⟩,scheduledStart := ⟨year,7,1⟩,agreementSigned := some ⟨year,6,30⟩}
theorem district_amendment_changes_anchor :
    districtOperational (summerDistrict 2025) = some ⟨2025,7,1⟩ ∧
    districtOperational (summerDistrict 2026) = none ∧
    districtStartFloor (summerDistrict 2026) = some ⟨2026,10,1⟩ :=
  by decide +kernel
end TaxLaw.StateProcedureLaw
