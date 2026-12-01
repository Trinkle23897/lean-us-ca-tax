import TaxLaw.CheckCorporateSalesDates
import TaxLaw.StateRetailTaxLayers

namespace TaxLaw.CheckCorporate
open Lean StatutoryCheck
open StateProcedureLaw (StateEarmark otherEarmarkTaxes)
open California (Date)

def laterDeposits : List (Date × Nat) → Nat
  | [] => 0
  | (enacted,cents)::rest =>
    if enacted.stamp ≤ 20110701 then laterDeposits rest else cents + laterDeposits rest

theorem deposits_by_enactment (p : StateEarmark) :
    otherEarmarkTaxes p = laterDeposits p.otherTaxDepositsByEnactment := by
  unfold otherEarmarkTaxes
  generalize p.otherTaxDepositsByEnactment = ds
  induction ds with
  | nil => rfl
  | cons row rest ih =>
    obtain ⟨d,n⟩ := row
    by_cases h : d.stamp ≤ 20110701
    · simp [laterDeposits,h,Nat.not_lt.mpr h,ih]
    · simp [laterDeposits,h,Nat.lt_of_not_ge h,ih]

def frozenPeriod (d : Date) (directorFoundExcess : Bool) :=
  SalesAct.freezeAllocation ⟨d,directorFoundExcess,none,0,0⟩
def AlreadyMet (d : Date) (directorFoundExcess : Bool) :=
  20110701 ≤ d.stamp ∧ d.stamp ≤ 20160630 ∧ directorFoundExcess

theorem all_credits_stand (d : Date) (over : Bool) :
    frozenPeriod d over ↔ AlreadyMet d over := GoodsLaw.no_adjustment _

structure SafetyDeposit where
  newCentsToFund2011ForPublicSafetyOnly : Nat
  priorExcessSatisfiesWithoutAdjustment : Bool
  deriving Repr, ToJson, DecidableEq

/-- The inputs are the current receipts and offsets still to be posted.
    They exclude prior credits, including any protected historical excess. -/
def safetyTransfer (p : StateEarmark) : SafetyDeposit :=
  ⟨p.receiptsNetOfRefundsAt10625PPM - otherEarmarkTaxes p,
    frozenPeriod p.transaction p.directorFound2011FundExcess⟩

def TreasuryDuty (p : StateEarmark) (v : SafetyDeposit) :=
  (v.priorExcessSatisfiesWithoutAdjustment ↔ AlreadyMet p.transaction p.directorFound2011FundExcess) ∧
   v.newCentsToFund2011ForPublicSafetyOnly +
      min (laterDeposits p.otherTaxDepositsByEnactment) p.receiptsNetOfRefundsAt10625PPM =
      p.receiptsNetOfRefundsAt10625PPM

theorem offset_without_double_counting (p : StateEarmark) (o : SafetyDeposit) :
    safetyTransfer p = o ↔ TreasuryDuty p o := by
  cases o
  simp [safetyTransfer,TreasuryDuty,←all_credits_stand,deposits_by_enactment]
  grind

def allocationDates (p : StateEarmark) :=
  p.transaction.valid && p.transaction.stamp < 20260101 &&
    p.otherTaxDepositsByEnactment.all (fun r => r.1.valid && r.1.stamp < 20260101)

def allocationGap := "Allocation or correction through 2025, with valid dates of enactment"

def fund2011 (p : StateEarmark) :=
  requireFacts (allocationDates p) allocationGap
    (assess true (frozenPeriod p.transaction p.directorFound2011FundExcess) (safetyTransfer p))

def Fund2011 (p : StateEarmark) (y : Outcome SafetyDeposit) :=
  Supported (allocationDates p) allocationGap
    (Determination True (AlreadyMet p.transaction p.directorFound2011FundExcess) (TreasuryDuty p) y) y

theorem public_safety_deposit (p : StateEarmark) (y : Outcome SafetyDeposit) :
    fund2011 p = y ↔ Fund2011 p y := by
  apply supported Iff.rfl
  exact determines (by simp) (all_credits_stand _ _) (offset_without_double_counting p) y

def safeEarmark := rule Fund2011 fund2011 public_safety_deposit
  {StateProcedureLaw.earmarkedDeposit with transaction := ⟨2025,5,1⟩}

theorem closed_period_and_first_day :
    safetyTransfer {StateProcedureLaw.earmarkedDeposit with transaction := ⟨2016,6,30⟩} = ⟨34500,true⟩ ∧
    safetyTransfer StateProcedureLaw.earmarkedDeposit = ⟨34500,false⟩ ∧
    fund2011 {StateProcedureLaw.earmarkedDeposit with
      transaction := ⟨2011,6,30⟩
      receiptsNetOfRefundsAt10625PPM := 10000
      otherTaxDepositsByEnactment := [] } = .ordinary ⟨10000,false⟩ := by decide +kernel

end TaxLaw.CheckCorporate
