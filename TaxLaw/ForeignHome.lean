import TaxLaw.BranchReturn
namespace TaxLaw.International
open Lean SourceReading

-- §911(e) applies to each election separately. The sixth tax year
-- following a revocation is the first requiring no consent.
structure ExclusionElection where
  chose : Bool
  lastRevocationYear : Option Nat
  reElectionPermission : Bool
  deriving Repr, ToJson, FromJson
def ready (v : ExclusionElection) :=
  !v.chose || v.reElectionPermission || v.lastRevocationYear.all (fun y => y+6 ≤ 2025)
structure HomeCost where
  worker : Foreign.Worker
  employerProvided : Nat
  eligiblePaidExpenses : Nat
  approvedExpenseLimit29b : Option Nat
  housing : ExclusionElection
  earnings : ExclusionElection
  disallowedAboveLineExpense44 : Nat
  oneYearOnlyCarry : Nat
  deriving Repr, ToJson, FromJson

def base32 (days : Nat) := if days == 365 then 20800 else (5699*days+50)/100
def normal29 (days : Nat) := if days == 365 then 39000 else (10685*days+50)/100
def approvedPercentages (v : HomeCost) :=
  let d := v.worker.qualifyingDays2025
  let allPay := v.worker.foreignWagesInPeriod
  v.worker.foreignTaxHome && Foreign.meets v.worker.test &&
  d > 0 && d ≤ 365 && allPay > 0 && v.employerProvided ≤ allPay &&
  (v.housing.chose || v.earnings.chose) && ready v.housing && ready v.earnings
structure Return2555 where
  expenseLimit : Nat
  baseAmount : Nat
  housingCost : Nat
  housingExcluded : Nat
  earnedExcluded : Nat
  netExcluded : Nat
  currentDeducted : Nat
  pastDeducted : Nat
  expiresUnused : Nat
  nextYearOnly : Nat
  deriving DecidableEq, Repr, ToJson
def lines2555 (p : HomeCost) : Return2555 :=
  let days := p.worker.qualifyingDays2025
  let n := p.worker.foreignWagesInPeriod
  let cap := p.approvedExpenseLimit29b.getD (normal29 days)
  let cost := if p.housing.chose then min p.eligiblePaidExpenses cap-base32 days else 0
  let taxFree := min p.employerProvided (Markets.scaled cost p.employerProvided n)
  let income := if p.earnings.chose then min (Foreign.limit days) (n-taxFree) else 0
  let room := n-taxFree-income
  let left := if p.employerProvided < n then cost-taxFree else 0
  let thisYear := min left room
  let last := min p.oneYearOnlyCarry (room-thisYear)
  ⟨cap,base32 days,cost,taxFree,income,taxFree+income-p.disallowedAboveLineExpense44,
    thisYear,last,p.oneYearOnlyCarry-last,left-thisYear⟩
def verifiedCost (q : HomeCost) :=
  let t := lines2555 q
  approvedPercentages q && q.disallowedAboveLineExpense44 ≤ t.housingExcluded+t.earnedExcluded &&
   (q.oneYearOnlyCarry == 0 || (q.housing.chose && q.employerProvided < q.worker.foreignWagesInPeriod))
def homeExclusion : Article "US:911" := ⟨direct verifiedCost lines2555⟩
theorem exclusions_within_earnings (q : HomeCost) (p : verifiedCost q) :
    let s := lines2555 q
    s.netExcluded+s.currentDeducted+s.pastDeducted ≤ q.worker.foreignWagesInPeriod ∧
    s.pastDeducted+s.expiresUnused = q.oneYearOnlyCarry := by
  have h : q.employerProvided ≤ q.worker.foreignWagesInPeriod := by
    simp [verifiedCost,approvedPercentages] at p
    grind
  simp only [lines2555]
  cases e : q.earnings.chose <;> simp only [Bool.false_eq_true,↓reduceIte] <;> omega
def overseas (both := true) (employee := 205000) : HomeCost :=
  ⟨⟨true,.presence true 337,365,205000⟩,employee,42700,none,
     ⟨both,none,false⟩,⟨true,some 2019,false⟩,0,0⟩
theorem cap_and_split :
    (lines2555 (overseas true)).housingExcluded = 18200 ∧
    (lines2555 (overseas true 102500)).housingExcluded = 9100 ∧
    (lines2555 (overseas true 102500)).currentDeducted = 9100 ∧
    ready ⟨true,some 2020,false⟩ = false := by decide +kernel

inductive ForeignAllowance where
  | civilianForeignArea (listedAuthority postDifferential : Bool)
  | outerUSNotAlaskaCOLA (qualifiedNotTitleII : Bool)
  | peaceCorpsOrFamily (termination leaveAllowance domesticLeaderTrainingFamily basicCompensation : Bool)
def allowanceExcluded : ForeignAllowance → Bool
  | .civilianForeignArea g p => g && !p
  | .outerUSNotAlaskaCOLA ok => ok
  | .peaceCorpsOrFamily t l f v => !(t || l || f || v)
def foreignCivil : Article "US:912" :=
  ⟨direct (fun x : ForeignAllowance × Nat => allowanceExcluded x.1) Prod.snd⟩
end TaxLaw.International
