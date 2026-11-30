import TaxLaw.HistoricAllocations
import TaxLaw.CaliforniaLinkedCredits

namespace TaxLaw.CorporateEarningsLaw
open Lean (FromJson ToJson)
open StateCreditLaw

/-- County codes are the California portion of the five-digit FIPS code. -/
def historicRegion (fips : Nat) : Option Nat :=
  if fips > 115 || fips % 2 != 1 then none
  else if [1,13,15,23,33,41,45,53,55,105,75,81,85,87,95,97].contains fips then some 1
  else if [25,29,37,59,65,71,73,79,83,111].contains fips then some 2
  else some 3

structure HistoricBuildingCosts where
  taxpayer : RestorationClaim
  calendarYearOfAllocation : Nat
  county : Nat
  application : Option FutureProject
  projectedJobs : Nat
  projectedRevenue : Nat
  publicIncentives : Nat
  unallocatedLastYear : Nat
  appropriatedNewProgram : Nat
  nextUnaided2025AffordableHousing : Bool
  principalResidenceFailureAfterAward : Bool
  partner : Option PartnerTransfer
  fullYearsBeforeOrdinarySale : Option Nat
  creditAllowedLostOnSale : Nat
  deriving Repr, ToJson, FromJson

def historicBuildingClaim (later corp : Bool) (x : HistoricBuildingCosts) : Option HistoricState := do
  let h ← caHistory later corp x.taxpayer
  if later && h.reduceBasis > 0 then
    let a ← x.application
    guard ((scheduleProject a).isSome && a.application.year ≤ x.calendarYearOfAllocation &&
      x.calendarYearOfAllocation ≤ x.taxpayer.site.placed && (historicRegion x.county).isSome &&
      x.taxpayer.site.allocated ≤ x.appropriatedNewProgram + x.unallocatedLastYear)
  return h

def preservationAdministration (residential : Bool) (x : HistoricBuildingCosts) : List Finding :=
  let file := instructionIf true
  [file "Historic Preservation Office duties.",file "Adopt implementing regulations under APA.",
   file "Joint written application, with expected economic benefits.",
   countIf true x.projectedJobs, amountIf true x.projectedRevenue, amountIf true x.publicIncentives] ++
   (if residential then [instructionIf x.taxpayer.site.residenceOnly "Agencies jointly assess public benefit of residence."] else []) ++
   [file "Check qualifications and Secretary of the Interior standards in 36 CFR Part 67.",
    file "Process all applications to approval or rejection."]

def preservationTaxRows (x : RestorationClaim) (grant : Option HistoricState) : List Finding :=
  [instructionIf true "Allocation does not establish eligibility.",
   optionalAmount (grant.map (·.forfeitedAllocation)) ++
     instructionIf (!x.workBeganInRegulatoryWindow) "Forfeit and return to the unallocated pool.",
   optionalAmount (grant.map (·.claimed.reductionOfDeductibleCosts)),
   optionalAmount (grant.map (·.reduceBasis)),
   countIf (grant.any (·.reduceBasis > 0)) x.site.placed,awardUse (grant.map (·.posted)) (some 8)]

def preservationExpenses (x : RestorationClaim) : Finding :=
  amountIf x.site.californiaApprovedTimelyQualifiedAndAuthorized x.site.caCost ++
    instructionIf true "§47(c)(2) costs may include tax-exempt use."

def preservationCertificate (x : RestorationClaim) : Finding :=
  amountIf (x.receivedCostCertificate && (x.site.caCost ≤ 250000 || x.signedByCPA)) x.site.allocated ++
    instructionIf (250000 < x.site.caCost) "Cost certificate requires licensed CPA."

def preservationSaleRules (corp : Bool) (x : HistoricBuildingCosts) : List Finding :=
  let p := x.partner.bind allocateHistoric
  let sale := x.fullYearsBeforeOrdinarySale
  [instructionIf x.partner.isSome "Apply partnership rules.",
   optionalAmount (p.map (·.1)) ++
     instructionIf p.isSome "Agreement controls regardless of federal allocation or substantial economic effect.",
   optionalAmount (p.map (·.2.1)) ++ optionalAmount (p.map (·.2.2.1)) ++
     countIf p.isSome ((p.map (·.2.2.2)).getD 0),
   instructionIf true "Apply §50(a) recapture and exceptions." ++
     shareIf sale.isSome (Incentives.rateRemaining (sale.getD 0)*x.creditAllowedLostOnSale) 5,
   instructionIf true (if corp then "May reduce tax below §23455 tentative minimum."
     else "May reduce §§17041 or 17048 and 17504 tax below tentative minimum."),
   instructionIf true "Survives §47 expiration or repeal.",
   instructionIf true "Fees limited to reasonable costs of specified administration."]

def preservationRates (x : RestorationClaim) : List Finding :=
  let bonus := enhancedRate x.location
  let route : Nat := match x.location with
    | .ordinary => 0 | .designatedSurplus => 1 | .lowIncomeHousing => 2 | .census => 3
    | .baseReuse => 4 | .denserMixedTransit _ => 5
  let category := fun n => ratioIf (bonus && route == n) 25 100
  [ratioIf (!bonus) 20 100,ratioIf bonus 25 100,category 1,category 2,category 3,category 4,category 5]

def historicFirstRows (corp : Bool) (x : HistoricBuildingCosts) : List Finding :=
  let y := x.taxpayer
  let b := y.site
  let g := historicBuildingClaim false corp x
  let gr := g.map (·.claimed.earned)
  let yr := x.calendarYearOfAllocation
  let pool := 2021 ≤ yr && yr ≤ 2027
  let home := b.residenceOnly
  let check := instructionIf true
  let only := fun (q : List Finding) => if corp then [] else q
  List.flatten [
    [stateCreditBasis corp ++ optionalAmount gr ++ reviewIf g.isNone "Confirm budget authorization."],
    preservationRates y,
    only [optionalAmount (gr.filter (fun _ => home)) ++
            instructionIf home "Completion year only, $5,000 through $25,000 once in ten years.",
          instructionIf home "Excluded from §47 phased rehabilitation rule."],
    [check "State property and cost definitions.",
     instructionIf y.inStateHistoricAndOnCaliforniaRegister "California registered §47(c)(3) structure."],
    only [amountIf (home && b.ownerOccupiedWithinTwoYears && b.modified86 ≤ 200000) b.modified86],
    [preservationExpenses y],
    only [instructionIf home "Count exterior work and essential systems."],
    [check "Disregard TCJA §13402(b)(1)(B).",check "Apply to CTCAC with Historic Preservation.",
     check "Provide required project information."],
    preservationTaxRows y g,
    preservationAdministration (!corp) x,
    [check "CTCAC duties.",check "Joint implementation.",
     instructionIf pool "First come, first served, including unused authorizations.",
     preservationCertificate y,check "Certify allocations.",check "Annual list to FTB of taxpayers, TINs and awards."],
    only [amountIf (home && x.principalResidenceFailureAfterAward) b.allocated ++
            instructionIf (home && x.principalResidenceFailureAfterAward) "Recapture under §17053.91(h)(5)."],
    [amountIf pool (50000000+x.unallocatedLastYear),amountIf pool 50000000,amountIf pool x.unallocatedLastYear],
    only [amountIf pool 10000000,amountIf (pool && home) 2000000 ++
            instructionIf pool "Unused residence allocation stays with qualified residences after 2025 reallocation."],
    [amountIf (pool && b.caCost < 1000000) 8000000 ++
       instructionIf pool "Apply §17053.91(i)(2)(C) first. Carry unused amounts to later nonresidence projects."],
    only [countIf (yr == 2025 && b.caCost ≥ 1000000 && x.nextUnaided2025AffordableHousing) 90 ++
            instructionIf (yr == 2025) "Make remaining 2025 reserves available starting July 1."],
    preservationSaleRules corp x,
    only [check "§41 findings for both parts.",check "Lower restoration cost and preserve cultural significance.",
          check "Measure economic impacts.",countIf true x.projectedJobs,amountIf true x.projectedRevenue,
          amountIf true x.publicIncentives,dateIf true ⟨2028,7,1⟩ ++ check "LAO report for 2025 and 2026."],
    [dateIf true ⟨if corp then 2027 else 2028,12,1⟩,amountIf (y.budgetAuthorizesAward == some false) 0]
  ]
end TaxLaw.CorporateEarningsLaw
