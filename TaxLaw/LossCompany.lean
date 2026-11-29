import TaxLaw.LossResident
import TaxLaw.CompanyChecks

namespace TaxLaw.Loss
open Lean

/-- §25108. Apply one company's NOL after apportionment and
    nonbusiness allocation. No sharing among unitary group members. -/
def statePosition (apportionableHere allocatedHere : Int) :=
  let amount := apportionableHere+allocatedHere
  (amount.toNat,(-amount).toNat)

theorem after_allocation (a b : Int) :
    let p := statePosition a b
    (p.1:Int)-p.2 = a+b ∧ (p.1 = 0 ∨ p.2 = 0) := by simp only [statePosition]; omega

structure CompanyYear where
  company : Corp.Corporation2025
  california : List Lot
  stateAMT : List Lot
  allPriorLimitationsAndNoOtherAdjustmentsConfirmed : Bool
  deriving Repr, ToJson, FromJson

structure CompanyResult where
  federal : LedgerResult
  california : LedgerResult
  stateAMT : LedgerResult
  disasterAMTLine7a : Nat
  generatedFederalFor2026 : Nat
  generatedCaliforniaFor2026 : Nat
  corporation : Corp.Both
  deriving Repr, ToJson

def disasterUsed (r : LedgerResult) := debited (r.use.filter Debit.wasProtected)

def configure (f : Corp.Corporation2025) (ca amt : LedgerResult) : Corp.Corporation2025 :=
  let special := disasterUsed ca
  {f with state := {f.state with
    ordinaryNOL := ca.canDeduct-special, eligibleDisaster := special,
    eligibleAMTNOL := amt.canDeduct, eligibleAMTDisaster := special}}

def corporation (x : CompanyYear) : Except String CompanyResult := do
  let f := x.company
  let s := f.state
  let us := f.us.losses.map (fun l => priorLot l.year l.remaining)
  if !x.allPriorLimitationsAndNoOtherAdjustmentsConfirmed ||
      s.eligibleDisaster+s.ordinaryNOL+s.eligibleAMTDisaster+s.eligibleAMTNOL > 0 ||
      !validLedger false us || !validLedger true x.california || !validLedger true x.stateAMT ||
      x.stateAMT.any Lot.protectedCA || s.solicitation.isSome || s.bankOrFinancial ||
      s.activities.daysInYear != 365 || f.us.regularFTC != 0 then
    throw "Require ordinary C corporation, no competing claims, verified NOL schedules in year order"
  let before ← Corp.calculate f
  if before.classification == .exempt then throw "Review exemption and short-year losses"
  let base := before.caBeforeLoss
  let pause := blocked 2025 false ⟨true,base,0,false,false⟩
  let ca := residentCA base false pause x.california
  let alt := residentCA before.california.amti true pause x.stateAMT
  let special := disasterUsed ca
  if special > 0 && alt.canDeduct+special > before.california.amti.toNat then
    throw "Review combined AMT absorption of disaster deduction and regular NOL"
  let tax ← Corp.calculate (configure f ca alt)
  let fed := regular tax.federal.beforeLoss us
  if tax.federal.loss.taxable != (tax.federal.beforeLoss-fed.canDeduct).toNat then
    throw "Federal NOL ledger and regular taxable income disagree"
  return ⟨fed,ca,alt,special,(-tax.federal.beforeLoss).toNat,(-base).toNat,tax⟩

theorem not_a_second_disaster (f : Corp.Corporation2025) (ca amt : LedgerResult) :
    (configure f ca amt).state.eligibleAMTDisaster = disasterUsed ca ∧
    (configure f ca amt).state.eligibleAMTNOL = amt.canDeduct ∧
    (configure f ca amt).us = f.us := ⟨rfl,rfl,rfl⟩

def testCompany (suspend : Bool) : CompanyYear :=
  let f := {Cases.company with
    operatingProfit := if suspend then 1000000 else 999999,
    us := {Cases.regularUS with losses := [⟨2017,200000⟩,⟨2022,750000⟩]}}
  let ordinary := [priorLot 2017 250000,priorLot 2022 450000,priorLot 2024 200000]
  let ca := priorLot 2016 5000 true :: ordinary
  ⟨f,ca,ordinary,true⟩

end TaxLaw.Loss
