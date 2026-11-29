import TaxLaw.OptionPriceAndLimits
namespace TaxLaw.MinimumLaw
open Lean
open ISO (Exercise Sale Disposed)
open California (Date)

structure SaleFacts where
  grant : Date
  transfer : Date
  day : Date
  paid : Nat
  valueWhenVested : Nat
  proceeds : Nat
  qualifiesExceptForPossibleEarlySale : Bool
  vestedAtTransferNoOtherBasisAdjustmentOrException : Bool
  lossIfAnyWouldBeRecognized : Bool
  deriving Repr, ToJson, FromJson

def twoYears (s : SaleFacts) := ISO.afterMonths s.grant 24
def anniversary (s : SaleFacts) := ISO.afterMonths s.transfer 12
def ordinarySale (s : SaleFacts) :=
  s.qualifiesExceptForPossibleEarlySale && s.vestedAtTransferNoOtherBasisAdjustmentOrException &&
  s.lossIfAnyWouldBeRecognized && s.day.valid2025 && s.grant.stamp ≤ s.transfer.stamp &&
  s.transfer.stamp ≤ s.day.stamp && [s.grant, s.transfer, twoYears s, anniversary s].all Date.valid

def listSale (s : SaleFacts) : Option Disposed :=
  if ordinarySale s then
    some (ISO.dispose (ISO.qualifies s.grant s.transfer s.day)
      (s.day.stamp > (anniversary s).stamp) (s.transfer.year == 2025)
      s.paid (s.valueWhenVested - s.paid) s.proceeds)
  else none

def Recognized (s : SaleFacts) (v : Disposed) :=
  ordinarySale s ∧
  v.longTerm = decide (s.day.stamp > (anniversary s).stamp) ∧
  v.qualified = decide (s.day.stamp > (twoYears s).stamp ∧ s.day.stamp > (anniversary s).stamp) ∧
  v.wages = (if v.qualified then 0 else min s.valueWhenVested s.proceeds - s.paid) ∧
  (v.wages:Int)+v.gain = (s.proceeds:Int)-s.paid ∧
  (if s.transfer.year=2025 then v.amtWages=v.wages ∧ v.amtGain=v.gain
   else v.amtWages=0 ∧ v.amtGain=(s.proceeds:Int)-max s.paid s.valueWhenVested)

private theorem identified (x : Disposed) (q lt same : Bool) (paid fmv price : Nat) :
    ISO.dispose q lt same paid (fmv-paid) price = x ↔
    x.longTerm=lt ∧ x.qualified=q ∧
    x.wages = (if x.qualified then 0 else min fmv price-paid) ∧
    (x.wages:Int)+x.gain = (price:Int)-paid ∧
    (if same then x.amtWages=x.wages ∧ x.amtGain=x.gain
     else x.amtWages=0 ∧ x.amtGain=(price:Int)-max paid fmv) := by
  cases x
  cases same <;> cases q <;> simp [ISO.dispose] <;> grind

theorem wage_basis_and_gain (s : SaleFacts) (v : Disposed) :
    listSale s = some v ↔ Recognized s v := by
  have periods : ISO.qualifies s.grant s.transfer s.day =
      decide (s.day.stamp > (twoYears s).stamp ∧ s.day.stamp > (anniversary s).stamp) := by
    rw [Bool.eq_iff_iff, decide_eq_true_eq]
    exact ISO.holding_iff _ _ _
  simp [listSale, identified, Recognized, periods]

def summaryOfSale (s : Exercise) (a : Sale) : SaleFacts :=
  ⟨s.grant.granted, s.exercised, a.day, a.shares * cost s, a.shares * s.valueAtExercise,
   a.price, true, true, true⟩

def firstPosition (d : Nat) :=
  summaryOfSale (marchSale d 1000).shares ⟨⟨2025,3,d⟩,1000,280000⟩

theorem no_second_spread (s : SaleFacts) (v : Disposed) (ok : Recognized s v) :
    saleDifference v = if s.transfer.year = 2025 then 0 else (s.valueWhenVested-s.paid:Nat) := by
  unfold Recognized at ok
  unfold saleDifference
  split <;> grind
end TaxLaw.MinimumLaw
