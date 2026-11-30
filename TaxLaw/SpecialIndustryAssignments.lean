import TaxLaw.FranchiseOfAClub
import TaxLaw.CombinedReportAuthority
import TaxLaw.LendersAndOrdinaryItems
import TaxLaw.WeightedMarketAndPayroll

namespace TaxLaw.CorporateEarningsLaw
open Lean (FromJson ToJson)
open CompanyGroupLaw

def homeOfIncomeRows (x : Multistate.Division) : List Finding :=
  let d := dividedSource x
  [balanceIf d.1.isSome (d.1.getD 0) ++
     instructionIf x.insideOutsideSource "Offshore air or sea transport belongs outside regardless of jurisdiction.",
   instructionIf d.2 "Disclose to the taxpayer the basis of FTB reapportionment."]

def specialFlightRows (t : AircraftYear) : List Finding :=
  let s := t.facts
  let a := s.timeAirAndGround
  let b := s.arrivalsDepartures
  let f := Multistate.aircraft a b
  let v := flightValue t
  [instructionIf s.coveredAircraft "Use the certificated carrier or air taxi property rule." ++
     reviewIf (s.coveredAircraft && v.isNone) "Check designated or annual statistics and both factors.",
   ratioIf v.isSome (3*a.here) (4*a.total),ratioIf v.isSome b.here (4*b.total),
   ratioIf v.isSome f.here f.total,shareIf v.isSome ((v.getD (0,1)).1) ((v.getD (0,1)).2),
   instructionIf (v.isSome && !t.annualAvailable) "Use FTB-designated representative periods by permission."]

def lawfulAdministration (p : AgencyAction) : List Finding :=
  let r := powerOf .rules p
  [instructionIf (r == .necessaryAdministration) "FTB may regulate during and after inclusion.",
   instructionIf (r == .forbiddenRegulation) "This authority cannot change membership or impose post-exit items."]

structure OutsideBanking where
  facility : ConstructionLaw.Accounts
  maintainedHere : Bool
  boardRecognized : Bool
  segregatedIntangible : Nat
  segregatedSales : Nat
  deriving Repr, ToJson, FromJson

def bankUnitRows (t : OutsideBanking) : List Finding :=
  let outside := ConstructionLaw.facility t.facility && t.maintainedHere
  let assigned := outside && t.boardRecognized
  [instructionIf outside "The international banking facility operates outside California." ++
     instructionIf assigned "Assign the following segregated intangible property and sales to that facility for factor purposes." ++
     amountIf assigned t.segregatedIntangible ++ amountIf assigned t.segregatedSales,
   instructionIf (Conform.coveredInstitution t.facility.bank) "Covered commercial, US branch or agency, Edge or agreement bank."]

def separatelyBookedDividends (p : CompanyGroupLaw.Context) : List Finding :=
  [amountIf true p.dividendRevenueCADomiciled ++ instructionIf true "Report this dividend revenue separately.",
   instructionIf p.pendingDividendLitigation "Avoid inference in the pending intercorporate dividend litigation."]

def sportsTeamRows (x : Team.Case) : List Finding :=
  let q := x.operator
  let team := Team.professional q
  let reciprocal := team && Team.reciprocal x
  let home := q.leagueTerritorialRightsInCalifornia
  let states := team && home && x.ownOtherStates.any Team.covered
  let standard := team && !reciprocal
  let a := Team.team x
  let here := fun (b : Bool) => balanceIf (b && a.here.isSome) (a.here.getD 0)
  let allHere := ratioIf (standard && home) 1 1
  let allAway := ratioIf (standard && !home) 0 1
  [instructionIf true "Apply the professional-team definitions.",
   instructionIf true "Operators may be individuals, corporations, associations, partnerships, LLCs, estates, trusts or combinations.",
   instructionIf true "Person includes individuals and corporations.",
   instructionIf team "Professional athletic team.",
   countIf (q.concurrentCompensatedParticipantsPublicContests ≥ 5) q.concurrentCompensatedParticipantsPublicContests,
   countIf (q.teamEntitiesInLeague ≥ 5 && q.caAndInterstateOrInternationalLeague) q.teamEntitiesInLeague,
   countIf (q.aggregatePaidAttendance ≥ 40000) q.aggregatePaidAttendance,
   amountIf (q.annualGrossIncomeDollars ≥ 100000) q.annualGrossIncomeDollars,
   instructionIf (team && home) "League territorial rights establish a California base." ++
     instructionIf (team && !home) "League territorial rights establish an outside base.",
   here standard,
   instructionIf standard "Average real and tangible property.",allHere,allAway,
   instructionIf standard "Total compensation.",allHere,allAway,
   instructionIf standard "Total sales.",allHere,allAway,
   instructionIf (states || reciprocal) "Compulsory taxable assignment to another jurisdiction.",
   balanceIf states (Team.relief x) ++ here states,
   here reciprocal ++ reviewIf (reciprocal && a.here.isNone) "Use the imposing jurisdiction's method.",
   instructionIf (team && a.treatedAsCorporationForMinimum) "Operator subject to minimum as a corporation." ++
     instructionIf (team && a.ownerMinimumSatisfied) "Entity payment satisfies owner with no other California business."]

def flightWithDelay : AircraftYear := ⟨⟨true,true,⟨60,100⟩,⟨20,100⟩,900000⟩,false,false,true,true⟩

theorem representative_requires_permission :
    ((flightValue flightWithDelay).map (fun z => z.1/z.2)) = some 450000 ∧
    flightValue {flightWithDelay with boardPermission := false} = none := by decide +kernel
end TaxLaw.CorporateEarningsLaw
