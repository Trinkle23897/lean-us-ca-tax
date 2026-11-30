import TaxLaw.CompanyBusinessTests
import TaxLaw.CitationsAndReleases

namespace TaxLaw.CorporateEarningsLaw
open Lean (FromJson ToJson)
open AnnualTaxLaw Expense

inductive PropertyDeduction where
  | standard | special24354_2 | other
  deriving Repr, ToJson, FromJson, DecidableEq

structure CitedCosts where
  expenses : Rent
  basisOfClaim : PropertyDeduction
  multipleOrFictitiousOwners : Bool := false
  divestedDuringNoncompliance : Bool := false
  deriving Repr, FromJson, ToJson

/-- Each entry concerns only interest, tax, depreciation or amortization.
    For corporate filers the ordinary group is §§24343–24345 and 24349.
    The specific §24354.2 item appears only in §24448. -/
def citedRent (company : Bool) (p : CitedCosts) : Rent :=
  let x := p.expenses
  {x with
    information := if company && p.basisOfClaim == .other then none else x.information
    citation := if company && p.basisOfClaim != .standard then none else x.citation}

def unfiledCostsRows (company : Bool) (p : CitedCosts) : List Finding :=
  let x := citedRent company p
  let d := monthsResult company x
  let report := x.information.filter sanctioned
  let count := ((d.map (·.informationMonths.length)).getD 0)
  [instructionIf report.isSome "Owner omitted or supplied false, misleading or incomplete §18642 information." ++
     reviewIf d.isNone "Check dates, exception and notices. §18642(d) expressly addresses §17299.9 reasonable cause.",
   optionalDate (report.map (·.due)) ++ instructionIf report.isSome "Start sixty days after due date and end at FTB determination of compliance." ++
     optionalDate (report.bind (·.ftbSatisfied)),
   ratioIf d.isSome count 12 ++ shareIf d.isSome (count*x.interestTaxDepreciationAmortization) 12 ++
     instructionIf d.isSome "Combined monthly denial after overlap." ++ optionalAmount (d.map (·.denied))]

def housingCostsRows (company : Bool) (p : CitedCosts) : List Finding :=
  let x := citedRent company p
  let d := monthsResult company x
  let h := x.citation.getD (cited 0)
  let incl := x.citation.isSome
  let occupied := h.agencyFindings matches .occupiedRentalViolation
  let abandoned := match h.agencyFindings with | .vacant n b _ => decide (n≥90) && b | _ => false
  let lender := match h.agencyFindings with | .vacant _ _ b => b | _ => false
  let staff := incl && (h.agencyFindings matches .employeeHousingExpired)
  let expired := incl && h.sixMonthsAndNoticeDeadlinePassedOrNoGoodFaithEffort
  let sent := incl && notifyFTB h
  let hold := incl && noForward h
  let refusal := hold && h.qualifiesForGeographicFinancingRefusal
  let months := ((d.map (·.citationMonths.length)).getD 0)
  let ins := instructionIf
  let report := ins true
  [optionalAmount (d.map (·.denied)) ++ ins true "Combined full-month add-back without duplicate months." ++ reviewIf d.isNone "Check dates, final appeal, ownership, referral exception and location.",
   ins (incl && substandard h) "Substandard housing in California.",
   ins (incl && (occupied || abandoned)) "Agency finding on occupied or vacant dwellings.",
   ins (incl && occupied) "Rental housing health, safety or building violation.",
   ins (incl && abandoned) "Vacant at least ninety days with serious violation threatening public health and safety.",
   ins expired "Missed compliance deadline or no good-faith effort.",
   ins expired "Written notice specifying section. Ordinary period runs to later of six months or notice deadline.",
   ins expired "Agency determination of no good-faith efforts also suffices.",
   ins staff "Employee Housing Act violation past thirty days or prescribed compliance date. Agency may extend for good cause.",
   ins (incl && substandard h) "Certified mail to last known address with appeal and tax consequences. Notify FTB if no appeal within ten days or if agency sustained, subject to exceptions.",
   ins sent "Include description or lot and block, parcel number and roll owner. Record with county and state tax consequences. Recording failure does not remove liability.",
   ins sent "From noncompliance notice until certified cure. Applies to subsequent owners after recording. Cost-limited fees. Mail and record release to expunge notice." ++ ratioIf sent months 12,
   ins (incl && p.multipleOrFictitiousOwners) "One bill-address notice suffices. Furnish taxpayer identifiers to FTB.",
   ins hold "Withhold forwarding to FTB.",
   ins (hold && h.solelyNaturalDisasterNoMoreThanThreeYears) "Sole natural disaster within three years.",
   ins (hold && h.financedRepairsStarted) "Financing secured and work begun.",
   ins refusal "Outside Health and Safety Code §35805(d) and both financing conditions satisfied.",
   ins refusal "Rehabilitation financing sought.",
   ins refusal "Refused solely due to location-wide financing practice for the housing type.",
   ins (incl && h.solelyChangedStandardNoSubstantialDanger) "Changed standards alone create no bar absent substantial danger.",
   ins (incl && p.divestedDuringNoncompliance) "Immediately report transferee name, address and transfer date for full or partial divestiture.",
   dateIf true ⟨2026,7,1⟩ ++ ins true "Agency's public 2025 enforcement report to its legislative body.",
   report "Written violation notices.",
   report "Timely cures.",
   report "Noncompliance notices.",
   report "Appeals.",
   report "Successful appeals.",
   report "Notices mailed to FTB.",
   report "Notices held under (d).",
   report "Extensions and mean duration.",
   report "Mean time from violation notice to FTB mailing in referred cases.",
   report "Cures after referral.",
   report "FTB disallowances, with later supplementation permitted.",
   ins (incl && lender) "Vacant subject property acquired by lender in federally related foreclosure or deed in lieu excluded."]

def rentalCostsCA (company : Bool) : CitedCosts :=
  {expenses := affectedTenancy company 90,basisOfClaim := .standard}
def barredRentClaim (k : PropertyDeduction) :=
  let p := {rentalCostsCA true with basisOfClaim := k}
  (monthsResult true (citedRent true p)).map (·.denied)

theorem overlap_cannot_count_june_twice :
    barredRentClaim .standard = some 5000 ∧
    barredRentClaim .special24354_2 = some 3000 ∧ barredRentClaim .other = some 0 :=
  by decide +kernel
end TaxLaw.CorporateEarningsLaw
