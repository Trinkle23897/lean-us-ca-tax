import TaxLaw.VehicleFeeExchange
import TaxLaw.RestrictedTransfers

namespace TaxLaw.CorporateEarningsLaw
open Lean (FromJson ToJson)
open California (Date)

structure LocalWeight where
  localAmount : Nat
  statewide : Nat
  deriving Repr, ToJson, FromJson

structure MunicipalContribution where
  vehicle : VehicleSubstitution
  county : String
  consolidated : Bool
  combinedLicenseFees : LocalWeight
  allCityFees : LocalWeight
  salesTransmitted : LocalWeight
  propertyReceipts : LocalWeight
  generalRevenue : Nat
  redistributedFromCappedCities : Nat
  paidInsteadOn : Option Date
  lawfulSource : Bool
  paidAmount : Nat
  previousReserveInterest : Nat
  retainedStillOwed : Nat
  deriving Repr, ToJson, FromJson

def municipalPoolPerMeasure (q : MunicipalContribution) :=
  let fee := q.combinedLicenseFees
  (350000000*(fee.statewide-fee.localAmount),3*fee.statewide)

def municipalMeasures (q : MunicipalContribution) :=
  let (pool,d) := municipalPoolPerMeasure q
  let x := q.allCityFees
  let y := q.salesTransmitted
  let z := q.propertyReceipts
  (pool*(x.localAmount*y.statewide*z.statewide+y.localAmount*x.statewide*z.statewide+
         z.localAmount*x.statewide*y.statewide),d*x.statewide*y.statewide*z.statewide)

def boundedMunicipalContribution (q : MunicipalContribution) :=
  let (a,d) := municipalMeasures q
  let general := q.generalRevenue*d
  (min (4*general) (max (2*general) (100*(a+q.redistributedFromCappedCities*d))),d*100)

def contributionForCityOrCounty (q : MunicipalContribution) : Option (Nat × Nat) := do
  guard (Allot.temporary q.vehicle.sales.fiscalStart)
  let county ← Allot.allocations.lookup q.county
  if q.consolidated then
    let v := q.combinedLicenseFees
    guard (v.statewide > 0 && v.localAmount <= v.statewide)
    return (county*v.statewide + 350000000*v.localAmount, v.statewide)
  if !q.vehicle.thisCity then return (county,1)
  guard ([q.combinedLicenseFees,q.allCityFees,q.salesTransmitted,q.propertyReceipts].all
     (fun a => a.statewide > 0 && a.localAmount <= a.statewide))
  return boundedMunicipalContribution q

def timelyInLieuTransfer (q : MunicipalContribution) :=
  let y := q.vehicle.sales.fiscalStart
  let ordinary := q.vehicle.thisCity && !q.consolidated
  let exact := (contributionForCityOrCounty q).any (fun (n,d) => q.paidAmount*d == n)
  ordinary && q.lawfulSource && exact &&
    q.paidInsteadOn.any (fun d => d.valid && Supp.fiscal d == y && d.stamp <= (Date.mk y 10 1).stamp)

def temporaryVehicleNet (q : MunicipalContribution) : Option (Nat × Nat) := do
  let fee ← vehicleAmount q.vehicle
  if !Allot.temporary q.vehicle.sales.fiscalStart || timelyInLieuTransfer q then return fee
  let (n,d) ← contributionForCityOrCounty q
  guard (n*fee.2 <= fee.1*d)
  return (fee.1*d-n*fee.2,fee.2*d)

def municipalComponent (active : Bool) (q : MunicipalContribution) (z : LocalWeight) : List Finding :=
  let (pool,d) := municipalPoolPerMeasure q
  [shareIf active (pool*z.localAmount) (d*z.statewide),
   ratioIf active z.localAmount z.statewide,
   amountIf active z.localAmount,
   amountIf active z.statewide,
   shareIf active pool d,
   ratioIf active 1 3,
   shareIf active pool q.combinedLicenseFees.statewide]

def cityCountyContributions (q : MunicipalContribution) : List Finding :=
  let y := q.vehicle.sales.fiscalStart
  let yes := Allot.temporary y
  let both := yes && q.consolidated
  let city := yes && q.vehicle.thisCity && !q.consolidated
  let cty := yes && (q.consolidated || !q.vehicle.thisCity)
  let v := q.combinedLicenseFees
  let due := contributionForCityOrCounty q
  let (n,d) := due.getD (0,1)
  let actual := temporaryVehicleNet q
  let raw := municipalMeasures q
  let instead := timelyInLieuTransfer q
  let reserve := q.previousReserveInterest > 0 && city && due.isSome
  List.flatten [[instructionIf yes "Apply for two fiscal years after computing ordinary section 97.70 entitlement.",
   instructionIf cty "Reduce county or consolidated county vehicle adjustment by schedule.",
   optionalAmount (if cty then Allot.allocations.lookup q.county else none),
   amountIf yes 350000000 ++ reviewIf yes "Listed county amounts sum to two dollars above aggregate. Check Controller schedule.",
   shareIf both (350000000*v.localAmount) v.statewide,
   ratioIf both v.localAmount v.statewide,
   amountIf both v.localAmount ++ instructionIf both "Use consolidated 2002–03 monthly vehicle fee reports.",
   amountIf both v.statewide ++ instructionIf both "Include all cities and consolidated counties.",
   amountIf both 350000000,
   shareIf city raw.1 raw.2 ++ instructionIf city "Add shares from 2002–03 city license fee, section 7204 Table 21A sales and city property tax reports."],
   municipalComponent city q q.allCityFees,
   municipalComponent city q q.salesTransmitted,
   municipalComponent city q q.propertyReceipts,
   [shareIf (city && due.isSome) n d ++ shareIf city (raw.1*100-4*q.generalRevenue*raw.2) (100*raw.2) ++ instructionIf city "Bound reduction by two and four percent of reported general revenue. Reallocate any excess among others proportionately.",
   dateIf yes ⟨2004,9,15⟩ ++ instructionIf yes "Controller informs county auditors.",
   amountIf yes 350000000 ++ instructionIf yes "Separate city and consolidated city total.",
   dateIf city ⟨y,10,1⟩ ++ instructionIf instead "Accept full timely in-lieu payment." ++ instructionIf (city && !instead) "Withhold from vehicle compensation.",
   instructionIf (city && q.lawfulSource) "Use resources free from federal and constitutional restrictions.",
   shareIf reserve (min n (q.previousReserveInterest*d)) d,
   instructionIf reserve "Retained amount is surplus to trust needs and free from public trust uses and restrictions.",
   amountIf (y >= 2006 && q.retainedStillOwed > 0) (min 500000 q.retainedStillOwed) ++ instructionIf (y >= 2006 && q.retainedStillOwed > 0) "Minimum annual repayment until restored, subject to statutory trust uses.",
   shareIf due.isSome n d ++ shareIf (yes && actual.isSome) (actual.getD (0,1)).1 (actual.getD (0,1)).2 ++ instructionIf due.isSome "Deposit contribution into ERAF under section 97.3(d). Second amount is net vehicle compensation." ++ reviewIf (yes && actual.isNone) "Verify all inputs and compensation coverage.",
   instructionIf (y >= 2005) "Exclude prior adjustments from recurring section 96.1 bases."]]

def startingVehicleAmounts (q : VehicleSubstitution) : List Finding :=
  let y := q.sales.fiscalStart
  let amount := vehicleAmount q
  let est := (amount.getD (0,1)).1
  let (now,old) := yearComparison q
  [dateIf (y == 2004) ⟨2004,9,1⟩ ++ amountIf (y == 2004 && amount.isSome) est ++
     amountIf (y == 2004 && amount.isSome) (est+q.otherCompensation) ++
     instructionIf (y == 2004) "Controller informs auditor of individual and countywide amounts.",
   dateIf (y == 2005) ⟨2005,10,15⟩ ++
     shareIf (y == 2005) ((q.actualAtTwoPercent-q.actual11005)*now) old ++
     instructionIf (y == 2005) "Consult State Audits and notify auditor of initial grown amount before true-up."]

def municipalDirectCheck (day : Nat) : MunicipalContribution :=
  ⟨adjustedCityYear 2004 false,"Alameda",false,⟨3,100⟩,⟨1,100⟩,⟨1,100⟩,⟨1,100⟩,
    10000000,0,some ⟨2004,10,day⟩,true,400000,0,0⟩

def cityRetainsLicense (day : Nat) := (temporaryVehicleNet (municipalDirectCheck day)).map fun (n,d) => n/d

theorem cash_paid_before_deadline_prevents_second_debit :
    cityRetainsLicense 1 = some 550000 ∧ cityRetainsLicense 2 = some 150000 := by decide +kernel

theorem second_county_schedule_total :
    (Allot.allocations.map Prod.snd).sum = 350000002 := by decide +kernel
end TaxLaw.CorporateEarningsLaw
