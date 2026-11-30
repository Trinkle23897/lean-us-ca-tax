import TaxLaw.InvestmentFinancing

namespace TaxLaw.BusinessCreditsLaw
open Lean
open California (Date)

inductive HistoricListing where
  | individualNational
  | nationalDistrict (significanceCertified : Bool)
  | localDistrict (significanceCertified statuteCertified nationalCriteriaCertified : Bool)
  | unregistered
  deriving DecidableEq, Repr, ToJson, FromJson

def approvedHistoric : HistoricListing → Bool
  | .individualNational => true
  | .nationalDistrict s => s
  | .localDistrict s a b => s && a && b
  | .unregistered => false

inductive HistoricRealty where
  | nonresidential | residentialRental | realProperty (classMonths : Nat) | other
  deriving DecidableEq, Repr, ToJson, FromJson

def rehabRealty : HistoricRealty → Bool
  | .nonresidential | .residentialRental => true
  | .realProperty m => decide (m > 150)
  | .other => false

structure RestorationExpense where
  incurred : Date
  amount : Nat
  realty : HistoricRealty
  improvement : Bool
  capital168Rehabilitation : Bool
  straightLineOrExceptedADS : Bool
  acquisition : Bool
  enlargement : Bool
  exemptUse168hAt50Pct : Bool
  leaseTooShort168c : Bool
  bonusDepreciationClaimed : Nat
  deriving Repr, ToJson, FromJson

def measurableCost (x : RestorationExpense) :=
  rehabRealty x.realty && x.capital168Rehabilitation && x.straightLineOrExceptedADS &&
    !x.acquisition && !x.enlargement && !x.leaseTooShort168c

def qualifyingCost (x : RestorationExpense) :=
  if measurableCost x && !x.exemptUse168hAt50Pct then x.amount-x.bonusDepreciationClaimed else 0

/-- One post-transition project. The expense list is restricted to
    eligible timing under §1.48-12, including eligible work before
    the selected test period. Classify exempt-use cost separately. -/
structure RestorationClaim where
  placed : Date
  usedBeforeWork : Bool
  listing : HistoricListing
  characterCertified : Bool
  depreciable : Bool
  phasedArchitecturalPlanBeforeWork : Bool
  periodStart : Date
  holdingStart : Date
  adjustedBuildingBasis : Nat
  expenses : List RestorationExpense
  unrecoveredProgressQRE : Nat
  use : AssetUse
  financing : InvestmentFinance
  serviceWindowAndOwnerChecked : Bool
  deriving Repr, ToJson, FromJson

def testPeriodMonths (q : RestorationClaim) :=
  if q.phasedArchitecturalPlanBeforeWork then 60 else 24

def testPeriodEndExclusive (q : RestorationClaim) := ISO.afterMonths q.periodStart (testPeriodMonths q)
def measuresAt (q : RestorationClaim) :=
  if q.periodStart.stamp < q.holdingStart.stamp then q.holdingStart else q.periodStart

def measuringExpenses (q : RestorationClaim) :=
  let measured := q.expenses.filter fun e => measurableCost e &&
    q.periodStart.stamp ≤ e.incurred.stamp && e.incurred.stamp < (testPeriodEndExclusive q).stamp
  (measured.map RestorationExpense.amount).sum
def eligibleRestoration (q : RestorationClaim) := (q.expenses.map qualifyingCost).sum

def projectKnown (q : RestorationClaim) :=
  let e := testPeriodEndExclusive q
  let year := if e.month == 1 && e.day == 1 then e.year-1 else e.year
  q.serviceWindowAndOwnerChecked && q.periodStart.valid && e.valid && q.holdingStart.valid &&
    q.placed.valid && q.placed.year == year && q.holdingStart.stamp ≤ q.placed.stamp &&
    q.expenses.all (fun x => x.incurred.valid && x.incurred.year ≤ q.placed.year &&
      x.bonusDepreciationClaimed ≤ x.amount)

/-- Only federal fields feed §1.47-7. The CA calculation requires
    its own CA allocation and basis. -/
def restorationHistory (q : RestorationClaim) : Option Incentives.Preservation := do
  guard (projectKnown q)
  let percent ← usePercent .rehab q.use
  let cost := eligibleRestoration q - q.unrecoveredProgressQRE
  let base ← financedBase q.financing .rehab cost
  let qualified := q.usedBeforeWork && approvedHistoric q.listing && q.characterCertified && q.depreciable
  return ⟨q.placed.year,qualified,q.adjustedBuildingBasis,measuringExpenses q,
    testPeriodMonths q,q.phasedArchitecturalPlanBeforeWork,DRD.ratio percent 10000 base.left,
    false,0,0,false,0,false,false,none,0⟩

def rehabShares (q : RestorationClaim) (year : Nat) : Option (Nat × Nat) :=
  (restorationHistory q).map (fun p => StateCreditLaw.rehabAnnual ⟨p,year⟩)

theorem historic_basis_reduced_once (q : RestorationClaim) (later : Nat)
    (p : Incentives.Preservation) (h : restorationHistory q = some p) (after : p.placed < later) :
    ((rehabShares q later).map Prod.snd) = some 0 := by
  simp only [rehabShares,h,Option.map_some,StateCreditLaw.rehabAnnual]
  split
  · rfl
  · simp
    omega

def borrowingForLandmark (tranche : Nat) : RestorationClaim :=
  let first : RestorationExpense :=
    ⟨⟨2024,5,1⟩,100000,.residentialRental,true,true,true,false,false,false,false,0⟩
  ⟨⟨2025,9,1⟩,true,.individualNational,true,true,false,⟨2024,1,1⟩,⟨2022,1,1⟩,
   104999,[first,{first with amount := 5000,exemptUse168hAt50Pct := true}],0,
   ordinaryAssetUse,⟨true,false,(BarrierLaw.splitDebt tranche).shareOfNonrecourse,true⟩,true⟩

theorem substantial_counts_exempt_use :
    let q := borrowingForLandmark 80000
    rehabShares q 2025 = some (400000,2000000) ∧
    rehabShares {q with adjustedBuildingBasis := 105000} 2025 = some (0,0) ∧
    rehabShares (borrowingForLandmark 80001) 2025 = some (79996,399980) ∧
    rehabShares q 2029 = some (400000,0) ∧ rehabShares q 2030 = some (0,0) := by decide +kernel

structure RestorationProgress where
  firstElectionYear : Nat
  physicalStart : Date
  expectedService : Date
  actualServiceYear : Option Nat
  firstRecaptureYear : Option Nat
  expectedQualifiedAtTestDate : Bool
  directlyPerformedShareBps : Nat
  /-- Costs for the year, including capitalized components only as
      irrevocably devoted. Builder advances are included here. -/
  chargeableIfSelfPaidIfOther : Nat
  builderLoansInCost : Nat
  completedCostThisYear : Nat
  unpaidLimitCarry : Nat
  priorExcessPayments : Nat
  chronologyAndAmountsChecked : Bool
  deriving Repr, ToJson, FromJson

def rehabilitationStart (p : RestorationProgress) :=
  if p.firstElectionYear ≤ p.physicalStart.year then p.physicalStart else Date.mk p.firstElectionYear 1 1
def progressAvailable (p : RestorationProgress) :=
  let d := rehabilitationStart p
  d.year ≤ 2025 && p.expectedQualifiedAtTestDate &&
    (ISO.afterMonths d 24).stamp ≤ p.expectedService.stamp &&
    !p.actualServiceYear.any (· ≤ 2025) && !p.firstRecaptureYear.any (· ≤ 2025)
def rehabilitatesDirectly (p : RestorationProgress) := decide (p.directlyPerformedShareBps > 5000)

structure ConstructionCarry where
  included : Nat
  excessPayments : Nat
  limitBalance : Nat
  deriving Repr, DecidableEq, ToJson

def progressSettlement (paid completed : Nat) : ConstructionCarry :=
  ⟨min paid completed,paid-completed,completed-paid⟩

theorem recognition_reconciles (paid completed : Nat) :
    let a := progressSettlement paid completed
    a.included+a.excessPayments = paid ∧ a.included+a.limitBalance = completed ∧
      (a.excessPayments = 0 ∨ a.limitBalance = 0) := by
  simp only [progressSettlement]; omega

def constructionBase (p : RestorationProgress) : Option ConstructionCarry := do
  let self := rehabilitatesDirectly p
  guard (p.chronologyAndAmountsChecked && p.physicalStart.valid && p.expectedService.valid &&
    (ISO.afterMonths (rehabilitationStart p) 24).valid && p.builderLoansInCost ≤ p.chargeableIfSelfPaidIfOther &&
    p.directlyPerformedShareBps ≤ 10000 && (p.priorExcessPayments == 0 || p.unpaidLimitCarry == 0) &&
    (!self || (p.priorExcessPayments == 0 && p.unpaidLimitCarry == 0)))
  if !progressAvailable p then return ⟨0,0,0⟩
  let paid := p.chargeableIfSelfPaidIfOther-p.builderLoansInCost
  if self then return ⟨paid,0,0⟩
  return progressSettlement (paid+p.priorExcessPayments) (p.completedCostThisYear+p.unpaidLimitCarry)

end TaxLaw.BusinessCreditsLaw
