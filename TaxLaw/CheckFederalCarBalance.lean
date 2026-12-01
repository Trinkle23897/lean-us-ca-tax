import TaxLaw.StatutoryCheck
import TaxLaw.CheckFederalCarSecurity

namespace TaxLaw.CheckFederalCarBalance
open Lean StatutoryCheck

open CheckFederalCarSecurity
open CheckFederalEnergyCosts (cents)
open California (Date)

-- Down payment and net positive trade-in value pay the non-SPVL
-- portion first. Customary products use the industry-wide standard.
structure Cost where
  carCents : Nat
  customaryDirectProductsCents : Nat
  otherFinancedItemsCents : Nat
  tradeInValueCents : Nat
  tradeInDebtCents : Nat
  cashDownCents : Nat
  deriving Repr, ToJson, FromJson

def financed (x : Cost) :=
  x.carCents+x.customaryDirectProductsCents+x.otherFinancedItemsCents+x.tradeInDebtCents -
    (x.tradeInValueCents+x.cashDownCents)

def capital (x : Cost) := min (financed x) (x.carCents+x.customaryDirectProductsCents)

def statuteCapital (x : Cost) :=
  let excessDebt := x.tradeInDebtCents-x.tradeInValueCents
  let payment := x.cashDownCents+(x.tradeInValueCents-x.tradeInDebtCents)
  x.carCents+x.customaryDirectProductsCents-(payment-(excessDebt+x.otherFinancedItemsCents))

theorem apply_to_negative_equity_first (x : Cost) : capital x = statuteCapital x := by
  simp only [capital,financed,statuteCapital]
  omega

structure Refinance where
  date : Date
  security : Collateral
  relatedCreditor : Bool
  principalImmediatelyBeforeCents : Nat
  newAmountCents : Nat
  deriving Repr, ToJson, FromJson

structure Loan where
  origin : Purchase
  outlay : Cost
  transfersToCurrentObligor : List Succession
  refinancings : List Refinance
  collateralDuringInterestPeriod : Collateral
  nowRelatedCreditor : Bool
  deriving Repr, ToJson, FromJson

def checkedThrough (day : Nat) (oldDate : Nat) : List Refinance → Bool
  | [] => true
  | r::rs => r.date.valid && oldDate ≤ r.date.stamp && r.date.stamp ≤ day &&
      r.newAmountCents > 0 && checkedThrough day r.date.stamp rs

def Loan.valid (x : Loan) (day : Nat) :=
  x.origin.date.valid && x.origin.date.stamp ≤ day && x.origin.car.gvwrLbs > 0 &&
    financed x.outlay > 0 && checkedThrough day x.origin.date.stamp x.refinancings

def Loan.started (x : Loan) := (x.refinancings.getLast?).map Refinance.date |>.getD x.origin.date

def retained (x : Loan) :=
  purchased x.origin && !(x.transfersToCurrentObligor.contains .otherTransfer) &&
    !x.nowRelatedCreditor && secured x.collateralDuringInterestPeriod

def eligible (x : Loan) : Prop :=
  coveredPurchase x.origin ∧ .otherTransfer ∉ x.transfersToCurrentObligor ∧
    secured x.collateralDuringInterestPeriod ∧ x.nowRelatedCreditor = false

theorem succession (x : Loan) : retained x = true ↔ eligible x := by
  simp [retained,eligible,origination]
  grind

-- If the new financing includes a cash-out or extra products,
-- only the previous outstanding qualifying balance can qualify.
def renewed (fraction : Rat) (r : Refinance) :=
  if secured r.security && !r.relatedCreditor then
    min (fraction*cents r.principalImmediatelyBeforeCents) (cents r.newAmountCents) /
      cents r.newAmountCents
  else 0

def refinanced (fraction : Rat) : List Refinance → Rat
  | [] => fraction
  | r::rs =>
    let balance := cents r.principalImmediatelyBeforeCents * fraction
    let loan := cents r.newAmountCents
    let eligibleDebt :=
      if r.relatedCreditor ∨ secured r.security = false then 0
      else if loan < balance then loan else balance
    refinanced (eligibleDebt / loan) rs

theorem refinancing (rs : List Refinance) (f : Rat) :
    rs.foldl renewed f = refinanced f rs := by
  induction rs generalizing f with
  | nil => rfl
  | cons r rs ih =>
    simp only [List.foldl_cons,ih,refinanced,renewed]
    congr 1
    cases r.relatedCreditor <;> cases secured r.security <;> simp
    all_goals grind

def portion (x : Loan) : Rat :=
  if retained x then x.refinancings.foldl renewed
    (cents (capital x.outlay) / cents (financed x.outlay))
  else 0

noncomputable def specified (x : Loan) : Rat := by
  classical
  exact if eligible x then refinanced
    (cents (statuteCapital x.outlay) / cents (financed x.outlay)) x.refinancings
    else 0

theorem allocated (x : Loan) : portion x = specified x := by
  have h := succession x
  simp only [portion,specified,refinancing,apply_to_negative_equity_first]
  grind

def current : Loan :=
  ⟨original,⟨2900000,100000,50000,1650000,2300000,100000⟩,
    [],[],.initial .firstVoluntary,false⟩

def rolled : Loan :=
  {current with
    refinancings := [⟨⟨2025,5,31⟩,.initial .firstVoluntary,false,3240000,4000000⟩]
    transfersToCurrentObligor := [.estate,.distributionToLegateeOrHeir]}

theorem heirs_and_cash_out :
    portion current * 72000 = 60000 ∧ portion rolled * 80000 = 54000 ∧
    portion {rolled with transfersToCurrentObligor := [.otherTransfer,.estate]} = 0 := by
  decide +kernel

end TaxLaw.CheckFederalCarBalance
