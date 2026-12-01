import TaxLaw.CheckAlternatives
import TaxLaw.LossLimits
import TaxLaw.Wealth

namespace TaxLaw.CheckFederalIncomeIndex
open Lean StatutoryCheck

structure Estate where
  tax2001Cents : Nat
  dsueAndOtherAuthorizedExclusionDollars : Nat
  specificExemptionDollars : Nat
  deriving Repr, ToJson, FromJson

def estate (x : Estate) : Outcome (Nat × Nat) :=
  let n := x.dsueAndOtherAuthorizedExclusionDollars
  .ordinary (Wealth.exclusion+n, min x.tax2001Cents (Wealth.maxCredit n - 20*x.specificExemptionDollars))

def estateLaw (x : Estate) (y : Outcome (Nat × Nat)) :=
  let n := x.dsueAndOtherAuthorizedExclusionDollars
  y = .ordinary (13990000+n, min (554180000+n*40-x.specificExemptionDollars*20) x.tax2001Cents)

theorem estate_agrees (x : Estate) (y : Outcome (Nat × Nat)) :
    estate x = y ↔ estateLaw x y := by
  simp [estate, estateLaw, Wealth.exclusion, Wealth.applicable_credit, Nat.min_comm, Nat.mul_comm, eq_comm]

def estateRule := rule estateLaw estate estate_agrees ⟨622200000,1000000,0⟩

structure Loss where
  corporation : Bool
  joint : Bool
  trades : Loss.Trade
  deriving Repr, ToJson, FromJson

def loss (x : Loss) : Outcome (Nat × Nat) :=
  if x.corporation then .outside
  else .ordinary (Loss.threshold x.joint, Loss.excess (Loss.result x.trades) x.joint)

def lossLaw (x : Loss) (y : Outcome (Nat × Nat)) :=
  let t := x.trades
  let threshold := 313000 * (if x.joint then 2 else 1)
  if x.corporation then y = .outside
  else y = .ordinary (threshold, t.eligibleDeductions -
    (threshold + t.noncapitalIncome + (min t.allGainsNet t.businessGainsNet).toNat))

theorem loss_agrees (x : Loss) (y : Outcome (Nat × Nat)) :
    loss x = y ↔ lossLaw x y := by
  have k : Loss.threshold x.joint = 313000 * (if x.joint then 2 else 1) := by
    unfold Loss.threshold; split <;> rfl
  have h : Loss.excess (Loss.result x.trades) x.joint = x.trades.eligibleDeductions -
    (Loss.threshold x.joint + x.trades.noncapitalIncome +
      (min x.trades.allGainsNet x.trades.businessGainsNet).toNat) := by
    unfold Loss.excess Loss.result Loss.admittedGains
    omega
  simp [loss,lossLaw,h,k]; grind

def lossRule := rule lossLaw loss loss_agrees ⟨false,true,⟨110000,800000,18000,5000⟩⟩

structure Preference where
  acquired : California.Date
  excluded1202Dollars : Nat
  deriving Repr, ToJson, FromJson

def preference (x : Preference) : Outcome (Nat × Nat) :=
  if !x.acquired.valid || x.acquired.year > 2025 then .needs "Acquisition date"
  else if x.acquired.stamp ≤ 20100927 then .ordinary (x.excluded1202Dollars,7*x.excluded1202Dollars)
  else .special (x.excluded1202Dollars,0)

def preferenceLaw (x : Preference) (y : Outcome (Nat × Nat)) :=
  if x.acquired.valid ∧ x.acquired.year ≤ 2025 then
    if x.acquired.stamp ≥ 20100928 then y = .special (x.excluded1202Dollars,0)
    else y = .ordinary (x.excluded1202Dollars,x.excluded1202Dollars*7)
  else y = .needs "Acquisition date"

theorem preference_agrees (x : Preference) (y : Outcome (Nat × Nat)) :
    preference x = y ↔ preferenceLaw x y := by
  simp [preference,preferenceLaw]; grind

def preferenceRule := rule preferenceLaw preference preference_agrees ⟨⟨2010,9,27⟩,100000⟩

structure Research where
  yearPaidOrIncurred : Nat
  amtCostBasisDollars : Nat
  regularDeductionDollars : Nat
  materialParticipation : Bool
  optionalTenYearWriteoff59e : Bool
  deriving Repr, ToJson, FromJson

def research (x : Research) : Outcome (Nat × Int) :=
  if x.yearPaidOrIncurred ≤ 1986 || x.yearPaidOrIncurred > 2025 then .outside
  else
    let regular := x.regularDeductionDollars * 10
    let allowed := if x.materialParticipation || x.optionalTenYearWriteoff59e then regular
      else if 2025 - x.yearPaidOrIncurred < 10 then x.amtCostBasisDollars else 0
    .ordinary (allowed, (regular : Int) - allowed)

def researchLaw (x : Research) (y : Outcome (Nat × Int)) :=
  if 1987 ≤ x.yearPaidOrIncurred ∧ x.yearPaidOrIncurred ≤ 2025 then
    let normal := 10*x.regularDeductionDollars
    if x.materialParticipation ∨ x.optionalTenYearWriteoff59e then y = .ordinary (normal,0)
    else if x.yearPaidOrIncurred < 2016 then y = .ordinary (0,normal)
    else y = .ordinary (x.amtCostBasisDollars,(normal : Int)-x.amtCostBasisDollars)
  else y = .outside

theorem research_agrees (x : Research) (y : Outcome (Nat × Int)) :
    research x = y ↔ researchLaw x y := by
  simp [research,researchLaw]; grind

def researchRule := rule researchLaw research research_agrees ⟨2025,10000,10000,false,false⟩

structure Educator where
  eligibleK12Position : Bool
  hoursInSchoolYear : Nat
  netQualifiedExpenses : Nat
  deriving Repr, ToJson, FromJson

def educator (x : Educator) : Outcome (Nat × Nat) :=
  let above := if x.eligibleK12Position && x.hoursInSchoolYear ≥ 900 then min x.netQualifiedExpenses 300 else 0
  .ordinary (above,0)

def educatorLaw (x : Educator) (y : Outcome (Nat × Nat)) :=
  if x.hoursInSchoolYear < 900 ∨ ¬x.eligibleK12Position then y = .ordinary (0,0)
  else y = .ordinary (min 300 x.netQualifiedExpenses,0)

theorem educator_agrees (x : Educator) (y : Outcome (Nat × Nat)) :
    educator x = y ↔ educatorLaw x y := by
  simp [educator,educatorLaw,Nat.min_comm]; grind

def educatorRule := rule educatorLaw educator educator_agrees ⟨true,900,410⟩

structure Giving where
  individual : Bool
  itemizes : Bool
  contributionBaseDollars : Nat
  ordinaryPublicCashDollars : Nat
  deriving Repr, ToJson, FromJson

def giving (x : Giving) : Outcome (Nat × Nat) :=
  let given := 100*x.ordinaryPublicCashDollars
  let limit := (if x.individual then 60 else 10)*x.contributionBaseDollars
  .ordinary (if x.individual && !x.itemizes then 0 else min given limit, given-limit)

def givingLaw (x : Giving) (y : Outcome (Nat × Nat)) :=
  let given := x.ordinaryPublicCashDollars*100
  let allowed := min (x.contributionBaseDollars*(if x.individual then 60 else 10)) given
  if x.itemizes ∨ ¬x.individual then y = .ordinary (allowed,given-allowed)
  else y = .ordinary (0,given-allowed)

theorem giving_agrees (x : Giving) (y : Outcome (Nat × Nat)) :
    giving x = y ↔ givingLaw x y := by
  cases v:x.individual <;> simp [giving,givingLaw,v,Nat.min_comm,Nat.mul_comm] <;> grind

def givingRule := rule givingLaw giving giving_agrees ⟨true,true,95000,60000⟩

structure Compensation where
  issuerSection12 : Bool
  issuerSection15d : Bool
  executiveOrFinancialOfficerOrActing : Bool
  otherTopThree : Bool
  previouslyCoveredAfter2016 : Bool
  remuneration : Nat
  disallowed280G : Nat
  deriving Repr, ToJson, FromJson

def compensation (x : Compensation) : Outcome (Nat × Nat) :=
  if !(x.issuerSection12 || x.issuerSection15d) ||
      !(x.executiveOrFinancialOfficerOrActing || x.otherTopThree || x.previouslyCoveredAfter2016) then .outside
  else
    let cap := 1000000 - x.disallowed280G
    .ordinary (min cap x.remuneration, x.remuneration - cap)

def compensationLaw (x : Compensation) (y : Outcome (Nat × Nat)) :=
  if (x.issuerSection12 ∨ x.issuerSection15d) ∧
      (x.otherTopThree ∨ x.executiveOrFinancialOfficerOrActing ∨ x.previouslyCoveredAfter2016) then
    let disallowed := x.remuneration - (1000000-x.disallowed280G)
    y = .ordinary (x.remuneration-disallowed,disallowed)
  else y = .outside

theorem compensation_agrees (x : Compensation) (y : Outcome (Nat × Nat)) :
    compensation x = y ↔ compensationLaw x y := by
  simp [compensation,compensationLaw]; grind

def compensationRule := rule compensationLaw compensation compensation_agrees ⟨false,true,false,false,true,1200000,0⟩

theorem annual_boundaries :
    educator ⟨true,899,400⟩ = .ordinary (0,0) ∧
    educator ⟨true,900,400⟩ = .ordinary (300,0) ∧
    preference ⟨⟨2010,9,27⟩,100⟩ = .ordinary (100,700) ∧
    preference ⟨⟨2010,9,28⟩,100⟩ = .special (100,0) ∧
    research ⟨2025,10000,10000,false,false⟩ = .ordinary (10000,90000) ∧
    research ⟨2025,10000,10000,true,false⟩ = .ordinary (100000,0) := by decide +kernel

end TaxLaw.CheckFederalIncomeIndex
