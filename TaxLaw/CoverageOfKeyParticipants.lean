import TaxLaw.CompanyBusinessTests
import TaxLaw.KeyWorkersAndVesting

namespace TaxLaw.CorporateEarningsLaw
open Lean (FromJson ToJson)
open RetirementLaw

structure EmployeeAssetValue where
  key : Bool
  formerKeyOnly : Bool
  servicesInLastYear : Bool
  definedBenefit : Bool
  balanceOrAccruedPresentValue : Nat
  ineligibleEmployeeRollover : Nat
  electedSEPContributionsInstead : Option Nat
  distributionsLastYearAllReasons : Nat
  earlierFourYearsOtherReasons : Nat
  deriving Repr, ToJson, FromJson

def heavyValue (q : EmployeeAssetValue) :=
  if !q.servicesInLastYear || q.formerKeyOnly then 0
  else q.electedSEPContributionsInstead.getD (q.balanceOrAccruedPresentValue-q.ineligibleEmployeeRollover) +
    q.distributionsLastYearAllReasons+q.earlierFourYearsOtherReasons

structure KeyEmployeeGroup where
  entries : List EmployeeAssetValue
  simplePlan : Bool
  safeHarborOnly : Bool
  starterDeferralsOnly : Bool
  aggregationAndBalancesEstablished : Bool
  planIsFirstYear : Bool
  endOfFirstOrPriorYear : California.Date
  individual : KeyWorker
  employerIsGovernment : Bool
  includedHeadcount : Nat
  officerRankByPay : Option Nat
  definedBenefit : Bool
  cliff : Bool
  creditedYears : Nat
  individualUnderServiceOrAgeExcluded : Bool
  goodFaithCollectiveUnit : Bool
  highestContributionRateBP : Nat
  underpinsGroupDB : Bool
  serviceInHeavyYearsWithCurrentOrFormerKeySince1984 : Nat
  testedCompensation : List Nat
  planNonforfeitableBP : Nat
  accruedSingleLifeOrTotalEmployerPayments : Nat
  priorMethodAndAncillaryRulesMet : Bool
  deriving Repr, ToJson, FromJson

def keyValueTotal (q : KeyEmployeeGroup) (select : EmployeeAssetValue → Bool) :=
  ((q.entries.filter select).map heavyValue).sum

def adjustedGroup (q : KeyEmployeeGroup) : GroupAssets :=
  ⟨q.entries.map (fun v => ⟨if v.key then heavyValue v else 0,heavyValue v⟩),
    q.simplePlan,q.safeHarborOnly,q.starterDeferralsOnly,q.employerIsGovernment⟩

def statusAtDetermination (q : KeyEmployeeGroup) : Option Bool := do
  guard (q.aggregationAndBalancesEstablished && q.endOfFirstOrPriorYear.valid &&
    q.entries.all (fun e => !(e.key && e.formerKeyOnly) && e.ineligibleEmployeeRollover ≤ e.balanceOrAccruedPresentValue))
  groupHeavy (adjustedGroup q)

/-- §1.416-1 rounds the officer ceiling up. Section 414(q)(5) workers
    are already removed from the headcount used here. -/
def officerCountCeiling (n : Nat) := min n (min 50 (max 3 ((n+9)/10)))

def employeeIsKey (q : KeyEmployeeGroup) :=
  if q.employerIsGovernment then some false
  else if q.individual.includedOfficerWithinLimit !=
      q.officerRankByPay.any (fun rank => 0 < rank && rank ≤ officerCountCeiling q.includedHeadcount)
  then none
  else keyWorker q.individual

def requiredHeavyPercentage (q : KeyEmployeeGroup) :=
  min 20 (2*q.serviceInHeavyYearsWithCurrentOrFormerKeySince1984)

def minimumSpecialAccrual (q : KeyEmployeeGroup) : Option Nat := do
  let active ← statusAtDetermination q
  let key ← employeeIsKey q
  if !active || key || q.goodFaithCollectiveUnit then return 0
  if q.definedBenefit then
    let n := q.testedCompensation.length
    guard (0 < n && n ≤ 5)
    return Retirement.centsUp (requiredHeavyPercentage q*q.testedCompensation.sum) (100*n)
  return EmployeePlan.minimumTop active (!q.individualUnderServiceOrAgeExcluded)
    q.underpinsGroupDB q.highestContributionRateBP q.individual.compensation

def keyPlanProtection (q : KeyEmployeeGroup) :=
  100*EmployeePlan.vested q.definedBenefit true q.cliff false false q.creditedYears

def specialBenefitPassed (q : KeyEmployeeGroup) : Option Bool := do
  let active ← statusAtDetermination q
  if !active || q.goodFaithCollectiveUnit then return true
  let n ← minimumSpecialAccrual q
  return q.planNonforfeitableBP ≥ keyPlanProtection q &&
     q.accruedSingleLifeOrTotalEmployerPayments ≥ n && q.priorMethodAndAncillaryRulesMet

def keyGroupExample (move : Nat) : KeyEmployeeGroup :=
  let v : EmployeeAssetValue := ⟨true,false,true,false,580000,0,none,5000,15000+move⟩
  let w : EmployeeAssetValue := ⟨false,false,true,false,401000,1000,none,0,0⟩
  ⟨[v,w],false,false,false,true,false,⟨2024,12,31⟩,⟨2025,0,80000,false⟩,
    false,51,none,false,false,3,false,false,220,false,3,[80000,75000],4000,1760,true⟩

theorem rounding_for_officers :
    officerCountCeiling 30 = 3 ∧ officerCountCeiling 31 = 4 ∧ officerCountCeiling 501 = 50 := by decide +kernel

theorem steep_change_in_accounts :
    minimumSpecialAccrual (keyGroupExample 0) = some 0 ∧
    minimumSpecialAccrual (keyGroupExample 1) = some 1760 ∧
    specialBenefitPassed {(keyGroupExample 1) with underpinsGroupDB := true} = some false := by decide +kernel
end TaxLaw.CorporateEarningsLaw
