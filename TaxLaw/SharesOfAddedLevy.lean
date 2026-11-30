import TaxLaw.CompanyBusinessTests
import TaxLaw.DistributingSupplementalLevy

namespace TaxLaw.CorporateEarningsLaw
open Lean (FromJson ToJson)
open California (Date)
open California.Statute (plusDays)

def reserveAdministration (q : Supp.Administrative) : List Finding :=
  let s := q.sampled
  let pass := Supp.surveyPass s && q.certificationStillValid
  let rule := instructionIf true
  [centsIf true (Supp.allowance q) ++ instructionIf (pass && q.methodAdoptedAndDirected) "Allocate before chapter 6 and section 75.70. Use only for administration regardless of cost date.",
   rule "Use county and consolidated county definitions here.",
   centsIf true q.directAndAllowedA87Cents ++ rule "Include only specified officer direct costs and audit-allowed A-87 indirect costs for administration, processing, collections and appeals.",
   instructionIf pass "Board certifies eligible county under both survey standards.",
   ratioIf (s.statutoryLevel > 0) s.averageLevel s.statutoryLevel ++ rule "Most recent Government Code 15640 average must meet 95 percent.",
   ratioIf (s.year >= 1996) s.sumAbsoluteValueDifferences s.requiredAssessedTotal ++ instructionIf (s.year >= 1996) "Deviation capped at 7.5 percent.",
   rule "Expire at next survey. Board may continue after non-sampling survey without significant problems per objective regulations. Problems require sampling. Uncertified county may fund an early survey."]

structure FirstCountyGrant where
  fiscalStart : Nat
  filed : Date
  certifiedByBoth : Bool
  financeApproved : Bool
  essentialCostsCents : Nat
  allocatedUnder7560Cents : Nat
  deriving Repr, ToJson, FromJson

def firstCountyClaims (q : FirstCountyGrant) : List Finding :=
  let window := q.fiscalStart == 1983
  let excess := q.essentialCostsCents - q.allocatedUnder7560Cents
  let timely := window && q.filed.valid && q.filed.stamp <= 19840115
  let pay := timely && q.certifiedByBoth && q.financeApproved
  [amountIf window 10075490 ++ instructionIf window "General Fund appropriates to new Supplemental Roll Administrative Cost Fund.",
   centsIf window excess,
   centsIf pay excess ++ instructionIf pay "Controller pays only prudent essential expenses certified by board and Finance.",
   dateIf window ⟨1984,1,15⟩ ++ dateIf timely ⟨1984,3,1⟩ ++ dateIf pay ⟨1984,4,15⟩ ++ instructionIf timely "Board forwards reviewed claim and recommendations. Finance submits approved claim for payment.",
   dateIf window ⟨1983,12,1⟩ ++ instructionIf window "Finance guidelines with board and county assessment, audit and collection representatives."]

inductive SupplementalAgency where
  | county | collegeOrSuperintendent | city | special | school
  deriving Repr, ToJson, FromJson, DecidableEq

structure RollDistribution where
  -- Amounts in this register are dollars. Weights for other entities and
  -- school ADA have different denominators. Select one payee and debt fund.
  register : Supp.Allocations
  agency : SupplementalAgency
  index : Nat
  debtFundIndex : Nat
  specialDistrictGovernedByCounty : Bool
  costReserve1984 : Nat
  currentRollFromEventThroughMay1984 : Bool
  deriving Repr, ToJson, FromJson

def rollPayment (q : RollDistribution) : Option (Nat × Nat) := do
  let a := q.register
  if a.fiscalStart == 1983 || q.currentRollFromEventThroughMay1984 then
    guard (q.agency == .school)
    let row ← a.schoolDistricts[q.index]?
    let den := (a.schoolDistricts.map (·.attendance)).sum
    guard (den > 0)
    return (a.basicAfter7560 * row.attendance,den)
  let schools := if a.fiscalStart == 1984 then
    a.schoolDistricts.map fun d => {d with multicountyNotControl := false, priorExcessTaxSchool := false}
    else a.schoolDistricts
  guard (a.fiscalStart > 1984 || (schools.map (·.attendance)).sum > 0)
  let (others,education) ← Supp.allocation {a with schoolDistricts := schools}
  if q.agency == .school then education[q.index]? else others[q.index]?

def supplementalDistributions (q : RollDistribution) : List Finding :=
  let a := q.register
  let y := a.fiscalStart
  let ok := y >= 1983 && a.periodClose.valid && Supp.fiscal a.periodClose == y
  let back := ok && y > 1983 && q.currentRollFromEventThroughMay1984
  let earliest := ok && (y == 1983 || back)
  let middle := ok && y == 1984 && !back
  let latest := ok && y >= 1985 && !back
  let amount := rollPayment q
  let p := amount.getD (0,1)
  let give := fun (ready : Bool) (agency : SupplementalAgency) =>
    shareIf (ready && q.agency == agency && amount.isSome) p.1 p.2 ++
    reviewIf (ready && q.agency == agency && amount.isNone) "Check section factor, attendance, pool and payee index."
  let special := q.agency == .special && q.specialDistrictGovernedByCounty
  let debts := fun (ready : Bool) => optionalAmount (if ready then a.debtLeviesByFund[q.debtFundIndex]? else none)
  let due := plusDays 30 a.periodClose
  let school := latest && q.agency == .school
  let district := a.schoolDistricts[q.index]?
  [give earliest .school ++ debts earliest ++ instructionIf earliest "Increased current-roll basic revenue to K-12 schools by certified advance ADA before redevelopment allocation. Excess-rate revenue follows levy fund.",
   instructionIf middle "Allocate independently of chapter 6 using section 97.5 factors.",
   amountIf middle a.hsc33670,
   amountIf middle q.costReserve1984,
   give middle .county,
   give middle .collegeOrSuperintendent,
   give middle .city,
   give middle .special ++ instructionIf (middle && special) "Section 98.6 applies.",
   give middle .school,
   debts middle,
   dateIf middle due,
   instructionIf latest "Use section 96.2 factors under this chapter after initial administrative reserve." ++ reviewIf (!ok) "Verify fiscal year and accounting close.",
   amountIf latest a.hsc33670,
   give latest .county,
   give latest .collegeOrSuperintendent,
   give latest .city,
   give latest .special ++ instructionIf (latest && special) "Section 98.6 applies.",
   give latest .school,
   debts latest,
   dateIf latest due ++ instructionIf (latest && a.population ≤ 500000) "County may allocate twice a year instead of after monthly or four-week period.",
   countIf (school && district.isSome) ((district.map Supp.counted).getD 0),
   countIf (school && district.any (·.multicountyNotControl)) 0,
   countIf (school && district.any (·.priorExcessTaxSchool)) 0,
   dateIf ok ⟨y,7,15⟩ ++ instructionIf ok "Superintendent certifies attendance to county auditor.",
   instructionIf (latest && (a.schoolDistricts.map Supp.counted).sum == 0) "Reallocate unused school share in proportion to aggregate eligible government shares.",
   dateIf ok ⟨y,11,15⟩ ++ dateIf ok ⟨y+1,4,15⟩ ++ instructionIf ok "Auditor furnishes school receipts estimates to state superintendent.",
   instructionIf back "Retain 1983–84 current-roll school rule." ++ instructionIf (back && y == 1984) "Apply to 1984–85 school apportionments."]

def countyCostBudget (deviation : Nat) : Supp.Administrative :=
  ⟨⟨2025,100,95,deviation,1000⟩,true,true,60000,1000000⟩

def countyCostShare (excess : Bool) : RollDistribution :=
  ⟨⟨2025,500000,⟨2025,12,31⟩,51000,1000,10,[2,3],
    [⟨200,false,excess⟩],[500]⟩,.county,0,0,false,0,false⟩

theorem zero_attendance_redistributes_remainder :
    rollPayment (countyCostShare false) = some (100000,10) ∧
    rollPayment (countyCostShare true) = some (100000,5) := by decide +kernel

theorem cost_reserve_never_exceeds_five_percent (q : Supp.Administrative) :
    20 * Supp.allowance q ≤ q.chapterReceiptsSince1987Cents := (Supp.both_limits q).2
end TaxLaw.CorporateEarningsLaw
