import TaxLaw.SalesRecoveryAndPledges
import TaxLaw.IncrementAndCountyCash

namespace TaxLaw.CorporateEarningsLaw
open Lean (FromJson ToJson)
open California (Date)

structure VehicleSubstitution where
  sales : SalesCompensation
  thisCity : Bool
  incorporated : Option Date
  orangeCounty : Bool
  estimatedAtTwoPercent : Nat
  estimated11005 : Nat
  actualAtTwoPercent : Nat
  actual11005 : Nat
  ordinaryPrior : Allot.VLF
  allMostRecentCities : Nat
  population : Nat
  allCityPopulation : Nat
  otherCompensation : Nat
  educationFundBeforeSales : Nat
  allSchoolRevenueExcludingExcess : Nat
  selectedSchoolRevenue : Nat
  selectedSchoolIsExcess : Bool
  pledged : ProtectedSchoolPledge
  deriving Repr, ToJson, FromJson

def recentIncorporation (q : VehicleSubstitution) :=
  q.thisCity && q.incorporated.any (fun d => 20040101 < d.stamp && d.stamp <= 20120101)

def comparableValuations (q : VehicleSubstitution) :=
  {q.ordinaryPrior with
    changeFirstYearInOrdinaryCity := q.thisCity && q.ordinaryPrior.changeFirstYearInOrdinaryCity && !recentIncorporation q}

def yearComparison (q : VehicleSubstitution) :=
  let z := comparableValuations q
  if z.changeFirstYearInOrdinaryCity
  then (z.currentOldArea,z.priorOldArea) else (z.currentNewArea,z.priorNewArea)

def vehicleAmount (q : VehicleSubstitution) : Option (Nat × Nat) := do
  let y := q.sales.fiscalStart
  guard (y >= 2004 && q.incorporated.all Date.valid)
  if recentIncorporation q then
    guard (y >= 2017)
    if y == 2017 then
      guard (q.allCityPopulation > 0 && q.population <= q.allCityPopulation)
      return (q.population*q.allMostRecentCities,q.allCityPopulation)
  let est := q.estimatedAtTwoPercent-q.estimated11005
  let actual := q.actualAtTwoPercent-q.actual11005
  if y == 2004 then return (est,1)
  let (newValue,old) := yearComparison q
  guard (old > 0)
  if y == 2005 then
    let pay := actual*newValue + actual*old
    guard (est*old <= pay)
    return (pay-est*old,old)
  let (n,d) := Allot.feePair (comparableValuations q)
  let oneTime := if !q.thisCity && q.orangeCounty && y == 2013 then 53000000 else 0
  return (n+d*oneTime,d)

def educationBeforeVehicle (q : VehicleSubstitution) : Option Nat := do
  let adjustment ← netSalesDraw q.sales
  let left := (q.educationFundBeforeSales : Int) - adjustment
  guard (left >= 0)
  return left.toNat

def schoolDeductionVehicle (q : VehicleSubstitution) : Option (Nat × Nat) := do
  let (a,d) ← vehicleAmount q
  let remaining ← educationBeforeVehicle q
  let all := a+q.otherCompensation*d
  let short := all-remaining*d
  let den := q.allSchoolRevenueExcludingExcess
  guard (short ≤ den*d)
  if short == 0 || q.selectedSchoolIsExcess then return (0,1)
  guard (q.selectedSchoolRevenue <= den)
  return (short*q.selectedSchoolRevenue,d*den)

def vehicleComputation (q : VehicleSubstitution) : List Finding :=
  let y := q.sales.fiscalStart
  let out := vehicleAmount q
  let applies := out.isSome
  let school := schoolDeductionVehicle q
  let (s,t) := school.getD (0,1)
  let (fee,d) := out.getD (0,1)
  let full := fee+q.otherCompensation*d
  let remaining := educationBeforeVehicle q
  let available := (remaining.getD 0)*d
  let payable := applies && school.isSome &&
    q.pledged.substituteRevenueAvailable >= q.pledged.totalPledgedDelinquentOtherwiseDrawn &&
    q.pledged.totalPledgedDelinquentOtherwiseDrawn*d <= full
  let special := recentIncorporation q
  let first := applies && y == 2004
  let second := applies && y == 2005
  let recurring := applies && y >= 2006 && !special
  let newCity := applies && special && y == 2017
  let afterNew := applies && special && y > 2017
  let orange := applies && !q.thisCity && q.orangeCounty
  let est := q.estimatedAtTwoPercent-q.estimated11005
  let actual := q.actualAtTwoPercent-q.actual11005
  let prior := q.ordinaryPrior.priorFeeAdjustmentWithoutExtraordinaryItems
  let (now,old) := yearComparison q
  let delta := (now : Int)-old
  let growth := fun (ready : Bool) (base : Nat) => signedShare ready (delta*base) old
  let rate := fun (yes : Bool) => ratioIf yes delta.natAbs old ++ instructionIf (yes && delta < 0) "Negative valuation change."
  let rule := instructionIf applies
  [rule "Apply after sales compensation." ++ reviewIf (y >= 2004 && !payable) "Verify availability after section 97.68, debt substitutes, municipal eligibility, assessment bases and fractional adjustments.",
   shareIf (applies && remaining.isSome) (min full available) d,
   shareIf (applies && remaining.isSome) (full-available) d ++ shareIf school.isSome s t ++ instructionIf school.isSome "Debit non-excess school and college districts in proportion to otherwise allocable revenue.",
   shareIf payable full d ++ instructionIf payable "Transfer to county treasury vehicle license fee property tax compensation fund.",
   rule "Allocate by entitled entity.",
   shareIf (payable && q.thisCity) fee d,
   shareIf (payable && !q.thisCity) fee d,
   shareIf payable fee (2*d) ++ dateIf payable ⟨y+1,1,31⟩ ++ dateIf payable ⟨y+1,5,31⟩,
   rule "Apply adjustment definitions.",
   instructionIf (applies && !special) "Ordinary city, county or consolidated county.",
   amountIf first est,
   amountIf first q.estimatedAtTwoPercent ++ instructionIf first "Estimate old two percent allocation including certifications.",
   amountIf first q.estimated11005,
   shareIf second (actual*now) old,
   amountIf second actual,
   amountIf second q.actualAtTwoPercent,
   amountIf second q.actual11005,
   growth second actual,
   amountIf second actual,
   rate second ++ instructionIf second "Use comparable old city boundaries in change year, new boundaries subsequently.",
   shareIf second fee d,
   amountIf (second && actual > est) (actual-est) ++ instructionIf (second && actual > est) "Add true-up.",
   amountIf (second && actual < est) (est-actual) ++ instructionIf (second && actual < est) "Subtract true-up.",
   shareIf recurring (prior*now) old,
   amountIf recurring prior ++ instructionIf recurring "Remove section 97.71 and 2005 true-up from prior calculation.",
   growth recurring prior,
   amountIf recurring prior,
   rate recurring ++ instructionIf recurring "Compare matching previous boundaries in first change year of ordinary city, current ones thereafter.",
   instructionIf special "City incorporated after January 1, 2004 through January 1, 2012 inclusive.",
   shareIf newCity fee d,
   countIf newCity fee,
   amountIf newCity q.allMostRecentCities,
   countIf newCity q.population,
   countIf newCity q.allCityPopulation,
   shareIf afterNew fee d,
   amountIf afterNew prior,
   growth afterNew prior,
   amountIf afterNew prior,
   rate afterNew,
   amountIf (orange && y == 2013) 53000000 ++ instructionIf (orange && y > 2013) "Retain full Orange adjustment in prior amount for growth.",
   shareIf applies full d,
   dateIf applies ⟨y+1,6,30⟩ ++ dateIf applies ⟨y+1,9,1⟩ ++ rule "Submit electronic detail to Controller for public compiled download.",
   instructionIf (applies && y >= 2005) "Exclude prior compensation from section 96.1 base.",
   rule "Successor taxes under Article XI section 15. Retain ability and obligation to service secured debt.",
   rule "Honor required allocation protections.",
   rule "Adjust to preserve excess and additional ERAF or equity entitlements.",
   rule "Preserve redevelopment allocations and increments.",
   rule "Preserve normal annual ad valorem growth methodology.",
   rule "Protect article 4 entitlements.",
   rule "Apply earlier tax exchanges and revenue sharing to in-kind compensation."]

def adjustedCityYear (year : Nat) (changeYear : Bool) : VehicleSubstitution :=
  ⟨endExchange year,true,some ⟨1902,8,2⟩,false,770000,220000,740000,220000,
   (Allot.cityChange changeYear).jurisdiction,988000,150000,410000,1500000,
   1960000,300000,100000,false,⟨10000,100,200,20000⟩⟩

def schoolChangeForCity (year : Nat) (first : Bool) :=
  (schoolDeductionVehicle (adjustedCityYear year first)).map (fun (n,d) => (n/d,n%d))

theorem city_boundary_rule_and_sales_draw_interact :
    schoolChangeForCity 2025 true = some (8000,0) ∧
    schoolChangeForCity 2025 false = some (0,0) ∧
    (schoolChangeForCity 2015 true).map Prod.fst = some 18666 := by decide +kernel

theorem new_city_calculation_uses_population :
    vehicleAmount {adjustedCityYear 2017 true with incorporated := some ⟨2012,1,1⟩} =
    some (988000*150000,410000) := by decide +kernel
end TaxLaw.CorporateEarningsLaw
