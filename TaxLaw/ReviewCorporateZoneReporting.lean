import TaxLaw.ReviewEvidence
import TaxLaw.ReviewCorporateZoneInvestments
import TaxLaw.ZoneReporting
import TaxLaw.BusinessDays
import TaxLaw.Procedure

namespace TaxLaw.ReviewCorporate
open CodeConstructionLaw ReviewEvidence
open Lean (FromJson ToJson)

open California (Date)
open BusinessCreditsLaw (QualifyingBusiness operatingInZone)

inductive BusinessRelationship where
  | directTrade | equity (investment : ZoneLot) | unrelated
  deriving Repr, ToJson, FromJson

structure WorkforceMonth where
  employeesAveraging30HoursPerWeek : Nat
  hoursOfEachOtherEmployee : List Nat
  deriving Repr, ToJson, FromJson

/-- The unrounded statutory measure and the alternative monthly convention
    in proposed §1.6039K-1(a)(4) are reported separately. -/
def fteTimes120 (m : WorkforceMonth) :=
  120*m.employeesAveraging30HoursPerWeek + m.hoursOfEachOtherEmployee.sum

def proposedMonthlyCount (m : WorkforceMonth) :=
  let full := (m.hoursOfEachOtherEmployee.filter (· ≥ 120)).length
  let remaining := (m.hoursOfEachOtherEmployee.filter (· < 120)).sum
  m.employeesAveraging30HoursPerWeek + full + (remaining+60)/120

structure FundPeriod where
  /-- Days represent failures remaining after §6724 relief. -/
  filing : Preparers.Funds
  yearEnd : Date
  organizationAsCorporationOrPartnership : Bool
  investsInZonePropertyOtherThanAnotherFund : Bool
  certificationEffective : Option Date
  interim : Option ZoneValuation
  finalValue : ZoneValuation
  relationship : BusinessRelationship
  business : Option QualifyingBusiness
  intendsToMeetOrOrganizedForZoneBusiness : Bool
  disposingInvestors : Nat
  months : List WorkforceMonth
  deriving Repr, ToJson, FromJson

def certifiedStart (q : FundPeriod) := q.certificationEffective.map (fun d =>
  if d.stamp < q.filing.start.stamp then q.filing.start else d)

def reportingVehicle (q : FundPeriod) : Option Bool := do
  guard (q.filing.start.valid && q.yearEnd.valid && q.yearEnd.stamp ≥ q.filing.start.stamp &&
    q.certificationEffective.all Date.valid)
  return q.filing.start.stamp > 20250704 && q.organizationAsCorporationOrPartnership &&
    q.investsInZonePropertyOtherThanAnotherFund && (certifiedStart q).any (·.stamp ≤ q.yearEnd.stamp)

def firstTest (q : FundPeriod) : Option Date := do
  let d ← certifiedStart q
  let interim := Procedure.months {d with day := 31} 5
  guard (interim.stamp < q.yearEnd.stamp)
  return interim

def valuationPair (q : FundPeriod) : Option (ZoneBalance × ZoneBalance) := do
  let final ← zoneBalance q.yearEnd q.finalValue
  match firstTest q,q.interim with
  | none,none => return (final,final)
  | some d,some v => return (← zoneBalance d v,final)
  | _,_ => none

def investmentStandard (rural : Bool) (q : FundPeriod) : Option Bool := do
  if !(← reportingVehicle q) then return false
  if rural && q.yearEnd.year < 2027 then return false
  let (a,b) ← valuationPair q
  let holding (s : ZoneBalance) : Markets.Fraction := ⟨if rural then s.rural else s.qualified,s.total⟩
  return Elections.fundProperty (holding a) (holding b)

def heldForReporting (q : FundPeriod) : Option Bool := do
  match q.relationship with
  | .unrelated => return false
  | .directTrade => return true
  | .equity lot =>
    let first ← certifiedStart q
    guard (first.stamp ≤ lot.property.measure.stamp && lot.property.measure.stamp ≤ q.yearEnd.stamp)
    if !ownershipInterest lot.property.kind then return false
    qualifiedLot lot

def businessStatementRequired (proposal : Bool) (q : FundPeriod) : Option Bool := do
  if !(← reportingVehicle q) then return false
  if proposal && (q.relationship matches .directTrade) then return false
  if !(← heldForReporting q) then return false
  if proposal && q.intendsToMeetOrOrganizedForZoneBusiness then return true
  let b ← q.business
  guard (b.tangiblePercentBP ≤ 10000 && b.localActiveIncomeBP ≤ 10000 &&
    b.activeIntangibleBP ≤ 10000 && b.nonqualifyingFinancialBP ≤ 10000)
  return operatingInZone b

/-- Published year-specific multipliers reproduce the rounded amounts in
    Rev. Proc. 2025-32 §4.59 and 2026-35 §4.64. Use a supplied adjustment
    for other years. This concerns the information return, independent of
    the monthly investment shortfall under §1400Z-2(f). -/
def zoneReportingFine (q : FundPeriod) : Option Nat := do
  if !(← reportingVehicle q) then return 0
  let f := q.filing
  let dates := f.requiredYear ≥ q.yearEnd.year
  let index := match f.requiredYear with
    | 2027 => (23,1000)
    | 2028 => (56,1000)
    | _ => (f.indexInc,f.indexDenom)
  guard (dates && index.2 > 0)
  return Preparers.fundFine {f with indexInc := index.1,indexDenom := index.2}

def reportingTerms (q : FundPeriod) : List (Norm Effect) :=
  let vehicle := reportingVehicle q
  let active := vehicle == some true
  let tests := valuationPair q
  let levels := tests.getD (⟨0,0,0⟩,⟨0,0,0⟩)
  let rural := investmentStandard true q
  let normal := investmentStandard false q
  let business := businessStatementRequired false q
  let proposed := businessStatementRequired true q
  let penalty := zoneReportingFine q
  let n := q.months.length
  let coverage := n > 0 && n == 1+12*q.yearEnd.year+q.yearEnd.month-(12*q.filing.start.year+q.filing.start.month)
  [clause vehicle.isSome False (.finding "Fund subject to annual reporting" active),
   clause active False (.duty "File a machine-readable annual information return giving each test valuation, portfolio and disposition details."),
   clause (active && (firstTest q).isSome) False (.date ((firstTest q).getD q.yearEnd)),
   clause (active && (firstTest q).isSome && tests.isSome) False (.ratio levels.1.qualified levels.1.total),
   clause active False (.date q.yearEnd),
   clause (active && tests.isSome) False (.ratio levels.2.qualified levels.2.total),
   clause (active && normal.isSome) False (.finding "Meets exact 90-percent investment test" (normal == some true)),
   clause (active && normal == some false) False (.reference "US:1400Z–2/f/1"),
   clause (active && rural == some true) False
     (.duty "Apply the rural substitutions and disclose the qualified rural opportunity property."),
   clause active False (.units "disposition statements to give investors" q.disposingInvestors),
   clause (business == some true) False
     (.duty "Furnish the fund the statutory business information needed for section 6039K(b)(5)."),
   clause (active && proposed.isSome) False
     (.finding "Separate business statement under the October 2026 proposal" (proposed == some true)),
   clause (active && coverage) False (.ratio ((q.months.map fteTimes120).sum) (120*n)),
   clause (active && coverage) False
     (.units "employee-months using the proposed 120-hour alternative and monthly rounding"
       (q.months.map proposedMonthlyCount).sum),
   clause (vehicle.isNone || (active && (tests.isNone || !coverage || business.isNone || penalty.isNone))) False
     (.missing "Designation, certification, timely measurements, business evidence, monthly hours or applicable indexed amount."),
   clause penalty.isSome False (.cents (100*penalty.getD 0))]

def firstFundReturn : FundPeriod :=
  let f := BusinessCreditsLaw.fundFirstYear
  let last : Date := ⟨2026,12,31⟩
  let test (d : Date) : ZoneValuation := ⟨d,f.fund.assetsEnd,[originalStock d]⟩
  ⟨f.fund,last,true,true,some f.fund.start,some (test ⟨2026,6,30⟩),test last,
    .equity (originalStock last),some exampleBusiness,true,f.disposingInvestors,
    List.replicate 12 ⟨2,[90,90]⟩⟩

def opportunityReview : Rule := rule reportingTerms firstFundReturn

theorem investment_failure_still_reported :
    let f := firstFundReturn
    let short := {f with finalValue := {f.finalValue with candidateLots := []}}
    firstTest f = some ⟨2026,6,30⟩ ∧ investmentStandard false f = some true ∧
    investmentStandard false short = some false ∧ reportingVehicle short = some true ∧
    zoneReportingFine f = some 255000 ∧ zoneReportingFine short = some 255000 ∧
    zoneReportingFine {f with filing := {f.filing with start := ⟨2025,7,4⟩}} = some 0 ∧
    (f.months.map fteTimes120).sum = 5040 ∧ (f.months.map proposedMonthlyCount).sum = 48 :=
  by decide +kernel

theorem direct_and_indirect_statement :
    let f := firstFundReturn
    let direct := {f with relationship := .directTrade}
    let fallsShort := {f with business := some {exampleBusiness with tangiblePercentBP := 6999}}
    businessStatementRequired false f = some true ∧
    businessStatementRequired false direct = some true ∧ businessStatementRequired true direct = some false ∧
    businessStatementRequired false fallsShort = some false ∧ businessStatementRequired true fallsShort = some true ∧
    businessStatementRequired false {f with business := none} = none ∧
    businessStatementRequired false {f with relationship := .unrelated} = some false :=
  by decide +kernel

set_option maxRecDepth 20000 in
theorem first_rural_year_and_one_test :
    let d : Date := ⟨2027,12,31⟩
    let lot := originalStock d
    let p := {lot.property with
      tract := BusinessCreditsLaw.designationExample 50
      acquired := ⟨2027,7,2⟩}
    let rural := {lot with property := p, value := 10800000, entirelyRuralTracts := true, ruralTestBP := 10000}
    let f := {firstFundReturn with
      filing := {firstFundReturn.filing with start := ⟨2027,1,1⟩, requiredYear := 2028, assetsEnd := 12000000}
      yearEnd := d, certificationEffective := some ⟨2027,7,1⟩
      interim := none, finalValue := ⟨d,12000000,[rural]⟩, relationship := .equity rural}
    firstTest f = none ∧ investmentStandard true f = some true ∧
    investmentStandard true {f with finalValue := ⟨d,12000000,[{rural with value := 10799999}]⟩} = some false ∧
    zoneReportingFine f = some 264000 := by decide +kernel

end TaxLaw.ReviewCorporate
