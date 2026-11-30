import TaxLaw.DwellingUses
import TaxLaw.IncomeExpenseReturns

namespace TaxLaw.IncomeDeductionsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (Resolution resolve permits prescribed_effect)

def shareLine (ok : Bool) (n d : Nat) : EstimateLine :=
  [clause (ok && d != 0) False (.fractionalDollars n d)]

def homeCostRows (x : HomeUse) : List EstimateLine :=
  let valid := canPriceUse x
  let resident := valid && residenceDays x.days ownDay
  let b := x.business
  let office := valid && x.use == .office
  let active := office && businessOffice b
  let rental := valid && x.use == .rent
  let care := valid && x.use == .dayCare
  let allowed := valid && qualifiesSpace x
  let cap := valid && (capApplies x || x.carryFromLastYear > 0) && !homeBar x
  let d := (allocationShare x).2
  [taxUnless resident (!homeBar x) "Disallow expenses attributed to use of this home." ++
     shareLine valid (spaceDeduction x) d ++
     missingEstimate (!valid) "Verify taxpayer, dwelling, use slices, allocable costs and hours.",
   baseLine valid x.independentDeductions,
   taxLine active "Regular exclusive business space.",
   taxLine (active && principalOffice b) "Principal place of business.",
   taxLine (active && b.normalBusinessMeetings) "Meeting space used in the normal course.",
   taxLine (active && b.detachedBusinessStructure) "Detached business structure.",
   taxUnless (office && b.employee) b.employerConvenience "Employee use fails the convenience test." ++
     taxLine (office && b.administrationNoOtherSubstantialFixedSite) "Management qualifies as a principal place.",
   taxLine (allowed && x.use == .inventory) "Regular storage at the sole fixed sales site qualifies.",
   shareLine (rental && allowed && !shortLet x) (currentPool x) d,
   taxLine (allowed && care) "Regular qualifying day care.",
   taxLine (care && licensedCare b) "Licensing condition satisfied for this accrual period.",
   taxLine (care && b.appliedAndNotRejected) "Pending application.",
   taxLine (care && b.registeredNotRevoked) "Effective state approval.",
   taxLine (care && b.exemptFromRegistration) "State exemption.",
   taxLine care "The licensing requirement applies to 2025 accrual periods.",
   shareLine (care && allowed && !b.exclusive) (currentPool x) d,
   baseLine cap (spaceCap x),baseLine cap x.incomeFromUse,
   baseLine cap (x.independentDeductions+x.otherActivityCosts),
   baseLine cap x.independentDeductions,baseLine cap x.otherActivityCosts,
   shareLine cap (unusedSpace x) d ++
     missingEstimate (valid && homeBar x && x.carryFromLastYear > 0) "Review prior carry from an earlier qualifying use.",
   taxLine ((office || rental) && b.rentedToEmployerWhileUsedForServices)
     "Employer rental prevents the office and rental exceptions during services."]

def residenceRows (x : HomeUse) : List EstimateLine :=
  let valid := canPriceUse x
  let days (p : HomeDay → Bool) := numbers valid (countDays x.days p)
  let equityDays (p : EquityLet → Bool) := days (fun d => d.rented && p d.equity)
  let fair := countDays x.days (fun d => fairPaid d && !ownDay d)
  let n := countDays x.days ownDay
  let p := x.period
  let rental := valid && x.use == .rent
  let home := valid && residenceDays x.days ownDay
  let short := valid && shortLet x
  [taxLine home "A residence for this year.",
   taxLine (valid && n > 14) "Exceeds fourteen personal days.",
   taxLine (valid && n*10 > fair) "Exceeds ten percent of nonpersonal fair-rent days.",
   numbers valid fair,days ownDay,
   days (fun d => ownDay d && (d.separatePrivateUseByOwnerShareholderOrFamily || familyLet d)),
   days (fun d => ownDay d && d.reciprocalArrangement),
   days (fun d => ownDay d && d.belowMarketPrivateUseOutside119),
   days HomeDay.solelyQualifyingRepairs,
   days principalLet,days (fun d => principalLet d && d.tenantHasInterest),
   equityDays (fun e => sharedLet e && e.fairAtAgreementConsideringOccupantInterest),
   equityDays sharedLet,equityDays (fun e => e.jointAcquirers ≥ 2 && qualifiedShare e),
   equityDays (fun e => e.entitledToOccupyAsMainHome && e.rentOwedToOtherOwner),
   equityDays EquityLet.entitledToOccupyAsMainHome,equityDays EquityLet.rentOwedToOtherOwner,
   equityDays qualifiedShare,
   days (fun d => ownDay d && x.duringQualifiedPeriod && omitForCap p d),
   taxLine (rental && (longLet p || saleLet p)) "Qualified rental period for the income ceiling.",
   numbers (rental && longLet p) p.consecutiveMonths,numbers (rental && saleLet p) p.consecutiveMonths,
   taxLine (rental && p.rentedOrHeldAtFairRateThroughout) "Market rent or availability throughout.",
   shareLine (rental && n > 0) (x.currentCosts * countDays x.days fairPaid) (daysUsed x),
   baseLine rental x.independentDeductions,
   taxLine valid "Apply unit and shareholder definitions.",
   taxUnless x.dwellingOrAppurtenance x.exclusivelyHotelOrSimilar "Dwelling or appurtenance.",
   taxLine x.exclusivelyHotelOrSimilar "Exclude the hotel portion.",
   taxLine (valid && x.sCorporation) "Use any shareholder for the owner and exchange tests.",
   taxLine home "Coordinate the residence limitation with the profit test.",
   taxLine home "Section 183 yields for this unit and year.",
   taxLine home "Count this year in the §183(d) presumption period.",
   taxLine (valid && x.qualifies162AwayExceptRentalTrade) "Preserve independent qualifying away-from-home costs.",
   taxLine short "Use the overriding short-rental rule.",
   baseLine short 0,baseLine short x.incomeFromUse ++ taxLine short "Exclude the stated gross rent."]

def vacationLet (n : Nat) : HomeUse :=
  {use := .rent,knownDisjointAndComplete:=true, days:=[
    {days:=30,separatePrivateUseByOwnerShareholderOrFamily:=true},
    {days:=n,rented:=true,fairOrdinaryRent:=true}],
   incomeFromUse:=7800,currentCosts:=9000}

structure RentalOnReturns where
  year : HomeUse
  singleResidentWages : Nat
  sameBasesAndExpensePoolNoSEorQbiOrOtherLimits : Bool
  deriving Repr, ToJson, FromJson

structure RentalBalance where
  excludedRent : Nat
  deduction : Nat
  carry : Nat
  includedNet : Nat
  federalAGI : Int
  caAGI : Int
  federalTax : Int
  stateTax : Int
  total : Int
  deriving Repr, ToJson, DecidableEq

-- A positive-income Schedule E rental with no extra allocation,
-- no services and no NIIT. The single resident has only wages and
-- this income. Mixed allocations with fractional dollars stay in
-- the paragraph reading until the return rounding method is known.
def residenceTaxes (r : RentalOnReturns) : Option RentalBalance := do
  let x := r.year
  guard (r.sameBasesAndExpensePoolNoSEorQbiOrOtherLimits && x.individual && x.use == .rent &&
     canPriceUse x && qualifiesSpace x && x.independentDeductions == 0 && x.otherActivityCosts == 0 &&
     !(shortLet x && x.carryFromLastYear > 0))
  let den := (allocationShare x).2
  guard (spaceDeduction x % den == 0 && unusedSpace x % den == 0)
  let allowed := spaceDeduction x / den
  let excluded := if shortLet x then x.incomeFromUse else 0
  guard (excluded+allowed ≤ x.incomeFromUse)
  let net := x.incomeFromUse - (excluded+allowed)
  guard (50000 ≤ r.singleResidentWages && r.singleResidentWages+net ≤ 200000)
  let h : TaxCode.Individual.Household :=
    {filing:=.single,head:={age:=35},wages:=r.singleResidentWages}
  let x' : Personal.Input := {base:={Cases.baseline.base with household:=h}}
  let b ← (Personal.calculate (OrdinaryBase.post x' net net 0 0)).toOption
  return ⟨excluded,allowed,unusedSpace x/den,net,b.federal.line.agi,b.california.worldAGI,
           b.federal.line.netTax,b.california.netTax,b.netTax⟩

def rentalBalanceRule (k : String) (r : RentalOnReturns) : Option (Resolution RentalBalance) := do
  guard (k == "US:280A" || k == "17201")
  let result ← residenceTaxes r
  return .onlyWhen true result result

theorem rentalBalance_cases (k : String) (r : RentalOnReturns) (v : RentalBalance) :
    resolve (rentalBalanceRule k) r = some v ↔ permits (rentalBalanceRule k) r v :=
  prescribed_effect _ _ _

def vacationSample (days : Nat) : RentalOnReturns := ⟨vacationLet days,80000,true⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
theorem fifteenth_rented_day :
    residenceTaxes (vacationSample 14) = some ⟨7800,0,0,0,80000,80000,9055,3196,12251⟩ ∧
    residenceTaxes (vacationSample 15) = some ⟨0,3000,0,4800,84800,84800,10111,3642,13753⟩ ∧
    residenceTaxes (vacationSample 366) = none := by decide +kernel

end TaxLaw.IncomeDeductionsLaw
