import TaxLaw.AdministeringDistrictTax
namespace TaxLaw.StateProcedureLaw
open Lean CodeConstructionLaw
open California (Date)
open California.Statute (plusDays)

inductive JusticeExpenditure where
  | provisionConstructionOrOperation | lawEnforcementOrPrevention
  | countyElectionCosts | countyTaxLitigationCosts | other
  deriving Repr, DecidableEq, ToJson, FromJson
structure JusticeProposal where
  ordinance : TaxOrdinance
  allOtherLocalRatesByArea : List (List Nat)
  specialElectionCalledBySupervisors : Bool
  constitutionalMajorityAmendmentEffective : Bool
  rateAndApplicableVoteStated : Bool
  fixedTermEnd : Option Date
  reductionAuthorizedByOrdinance : Bool
  reductionApprovedOn : Option Date
  boardFoundReducedFundsSufficient : Bool
  intendedUses : List JusticeExpenditure
  asOf : Date
  validityOfAdoptionBondsOrProceedingsChallenged : Bool
  ccp860Proceeding : Bool
  partialInvalidityHeld : Bool
  independentlyEffective : Bool
  deriving Repr, ToJson, FromJson
def justiceElectors (q : JusticeProposal) :=
  let threshold := if q.constitutionalMajorityAmendmentEffective then VoteRule.majority else .twoThirds
  q.ordinance.district == .county "San Diego" && q.specialElectionCalledBySupervisors &&
   q.ordinance.specificPurposes && districtBallot q.ordinance threshold
def justiceCombinedLimit (q : JusticeProposal) :=
  largestOverlap q.allOtherLocalRatesByArea ≥ largestOverlap q.ordinance.otherCountedPPM &&
    largestOverlap q.allOtherLocalRatesByArea + q.ordinance.ratePPM ≤ 22500
def authorizesJusticeTax (q : JusticeProposal) :=
  let o := q.ordinance
  o.proposedByDistrictBody && justiceElectors q && justiceCombinedLimit q && o.ratePPM == 5000 &&
   q.rateAndApplicableVoteStated && districtForm o && withinDistrictLimit o &&
   q.asOf.valid && o.election.stamp ≤ q.asOf.stamp
def justiceEffective (q : JusticeProposal) := plusDays 2 q.ordinance.election
def initialJusticeDate (q : JusticeProposal) := firstDistrictQuarter (justiceEffective q)
def justiceReductionDate (q : JusticeProposal) : Option Date := do
  let authorized ← q.reductionApprovedOn
  guard (authorizesJusticeTax q && q.reductionAuthorizedByOrdinance && q.boardFoundReducedFundsSufficient &&
    authorized.valid && (justiceEffective q).stamp ≤ authorized.stamp && authorized.stamp ≤ q.asOf.stamp)
  -- Reduction uses "110 days or more", unlike the original imposition.
  return nextQuarterAfter (plusDays 109 authorized)
def justiceCollectionRate (q : JusticeProposal) : Option Nat := do
  guard (authorizesJusticeTax q)
  let first := initialJusticeDate q
  let effective ← districtOperational {q.ordinance with scheduledStart := first}
  guard (effective.stamp ≤ q.asOf.stamp && q.fixedTermEnd.all (fun d => d.valid && q.asOf.stamp ≤ d.stamp))
  return if (justiceReductionDate q).any (fun d => d.stamp ≤ q.asOf.stamp) then 2500 else 5000
def justiceFacilityRows (src : String) (q : JusticeProposal) : Plan Effect :=
  let proposal := q.ordinance
  let county := proposal.district == .county "San Diego"
  let authorized := authorizesJusticeTax q
  let current := justiceCollectionRate q
  let reduced := justiceReductionDate q
  let constitutional := q.constitutionalMajorityAmendmentEffective
  let voted := justiceElectors q
  let contest := county && q.validityOfAdoptionBondsOrProceedingsChallenged
  let rows := if src == "7286.30" then
     [directRow county "Legislative findings of overcrowding, releases and inadequate justice, law enforcement and crime prevention funding support an expedited voter-approved special tax."]
    else if src == "7286.31" then
     [[clause authorized False (.instruction "Supervisors may impose the half-percent levy without affecting other taxing authority."),
       clause current.isSome False (.rate (current.getD 0) 1000000)],
      [clause county False (.instruction "Count Part 1.5, Part 1.6 and all other local sales or transactions and use taxes against 2.25%."),
       clause (county && !justiceCombinedLimit q) False (.instruction "Combined local rates fail the county ceiling test.")]]
    else if src == "7286.32" then
     [[clause voted False (.instruction "Supervisors must adopt the countywide ordinance after the required special election including incorporated and unincorporated territory."),
       clause authorized False (.instruction "Effective 48 hours from close of polls. Collect under §7286.35."),
       clause authorized False (.deadline (justiceEffective q))],
       directRow (county && constitutional) "A qualifying constitutional amendment substitutes majority approval despite §7286.38."]
    else if src == "7286.33" then
     [[clause county False (.instruction "State rate and required voter approval. A term and conditional power of reduction may be specified."),
       clause reduced.isSome False (.instruction "The board authorized a quarter-percent rate after finding sufficiency for outstanding justice-facility obligations.")]]
    else if src == "7286.34" then
     [[clause authorized False (.instruction "The supervisors alone select justice facilities, law enforcement and prevention, county election costs or county tax litigation expenses."),
       clause (authorized && q.intendedUses.contains .other) False (.instruction "The expenditure includes a project outside the statutory list.")]]
    else if src == "7286.35" then
     [[clause authorized False (.deadline (initialJusticeDate q))],
      [clause reduced.isSome False (.deadline (reduced.getD q.asOf))],
      [clause authorized False (.instruction "Before collection the supervisors must contract with the board for all administration and operation."),
       clause (authorized && !proposal.agreementSigned.any (fun d => d.valid && d.stamp < (initialJusticeDate q).stamp)) False
          (.review "The contract was missing or late. Apply the contract timing provision in §7270.")]]
    else if src == "7286.36" then
     [[clause contest False (.instruction "Challenge adoption, bond issuance or related proceedings under CCP §860 et seq."),
       clause (contest && !q.ccp860Proceeding) False (.instruction "Absent such a proceeding the tax, bonds, adoption, approval and related proceedings stand as valid and incontestable.")]]
    else if src == "7286.37" then
     [directRow (county && q.partialInvalidityHeld && q.independentlyEffective)
       "Preserve provisions and applications capable of independent effect."]
    else [[clause county constitutional (.instruction "Article XIII A §4 requires two-thirds approval for this special tax."),
       clause (county && constitutional) False (.instruction "The majority rule in §7286.32(b) governs.")]]
  ⟨src,rows⟩
def justiceProject : JusticeProposal :=
   let o := districtMeasure (.county "San Diego") true
   let levy := {o with
     ratePPM := 5000,useRatePPM := 5000,otherCountedPPM := [[5000]],
     election := ⟨2024,12,10⟩,scheduledStart := ⟨2025,7,1⟩}
   ⟨levy,[[12500,5000]],true,false,true,none,true,some ⟨2025,12,12⟩,true,
     [.provisionConstructionOrOperation],⟨2026,4,2⟩,true,true,true,true⟩
theorem initial_and_reduced_quarter_rules :
    let q := justiceProject
    initialJusticeDate q = ⟨2025,7,1⟩ ∧
    justiceReductionDate q = some ⟨2026,4,1⟩ ∧
    justiceCollectionRate {q with asOf := ⟨2026,3,31⟩} = some 5000 ∧
    justiceCollectionRate q = some 2500 ∧
    justiceCollectionRate {q with boardFoundReducedFundsSufficient := false} = some 5000 ∧
    !authorizesJusticeTax {q with allOtherLocalRatesByArea := [[12500,6250]]} :=
   by decide +kernel
end TaxLaw.StateProcedureLaw
