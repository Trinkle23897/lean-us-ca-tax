import TaxLaw.StatutoryCheck
import TaxLaw.CheckFederalSale
import TaxLaw.CheckFederalTaxes
import TaxLaw.CheckFederalEnergyCosts

namespace TaxLaw.CheckFederalAssetCost
open Lean StatutoryCheck

open CheckFederalEnergyCosts (Money cash cents)
open CheckFederalSale (Basis)

inductive Debt where
  | ordinary (issuePrice1273or1274 : Nat)
  | section1273b4 (statedPrincipal unstatedInterest483 : Nat)
  | exempt11274_2j (presentValuesOfNoncontingentPayments : List Nat)
  deriving Repr, ToJson, FromJson

def financed : Debt → Nat
  | .ordinary n => n
  | .section1273b4 p i => p-i
  | .exempt11274_2j payments => payments.sum

structure Cost where
  cashToSellerIncludingTaxReimbursement : Nat
  otherPropertyAtTaxValue : Nat
  debtGiven : List Debt
  acquisitionCosts : Nat
  deriving Repr, ToJson, FromJson

def consideration (c : Cost) :=
  c.cashToSellerIncludingTaxReimbursement + c.otherPropertyAtTaxValue +
    (c.debtGiven.map financed).sum + c.acquisitionCosts

structure Tax where
  period : CheckFederalTaxes.Sale
  -- Amount paid to the taxing authority or assumed by the buyer
  -- outside the stated consideration. The seller's part adds to
  -- cost, and reimbursement of the buyer's part comes out of cost.
  buyerPaysOrAssumes : Nat
  deriving Repr, ToJson, FromJson

def good (t : Tax) := t.period.valid && t.buyerPaysOrAssumes ≤ t.period.taxCents

def taxAdjustment (t : Tax) :=
  let split := CheckFederalTaxes.prorate t.period
  cents t.buyerPaysOrAssumes - cents split.buyerCentsTimesDen / cents split.denominator

def reallocated (t : Tax) :=
  let split := CheckFederalTaxes.allocation t.period
  let own := cents split.buyerCentsTimesDen / cents split.denominator
  let paid := cents t.buyerPaysOrAssumes
  max 0 (paid-own) - max 0 (own-paid)

theorem either_party_can_pay (t : Tax) (h : good t) : taxAdjustment t = reallocated t := by
  have hv : t.period.valid = true := (Bool.and_eq_true_iff.mp h).1
  simp only [taxAdjustment,reallocated,CheckFederalTaxes.title_split t.period hv]
  grind

def adjusted (c : Cost) (ts : List Tax) := cents (consideration c) + (ts.map taxAdjustment).sum
def basis (c : Cost) (ts : List Tax) := (ts.map reallocated).sum + cents (consideration c)

theorem price_and_taxes (c : Cost) (ts : List Tax) (h : ts.all good) :
    adjusted c ts = basis c ts := by
  have m : ts.map taxAdjustment = ts.map reallocated := by
    apply List.map_congr_left
    intro a k
    exact either_party_can_pay a (List.all_eq_true.mp h a k)
  simp only [adjusted,basis,m]
  exact Rat.add_comm _ _

inductive Chapter where
  | subchapterO | corporateC | partnershipK | gainsAndLossesP
  deriving Repr, DecidableEq, ToJson, FromJson

inductive Facts where
  | purchase (outlay : Cost) (tax : List Tax)
  | substitute (source : Chapter) (amount : Option Basis)
  | investmentUnit (cost : Cost) (componentFmvCents : List Nat)
  | differentDigitalAssetsExchanged (valueAtExchange firstAndCascadingFees : Nat)
  deriving Repr, ToJson, FromJson

inductive Report where
  | purchase (basisForGainAndLoss : Money)
  | substitution (source : Chapter) (basisFor1011 : Basis)
  | components (costs : List Money)
  | digital (basisCents dispositionCostsAllocatedToTransferredAssetCents : Nat)
  deriving Repr, DecidableEq, ToJson

def property := "核对 §164(d) 每一物业计税年度、交割日、实付款及承担的税款"
def exception := "需取得适用替代条款计算的利得和损失两类初始基础"
def value := "需投资单位各组成部分的公允市价"
def allocation (x total part : Nat) := cash (cents x * cents part / cents total)

def run : Facts → Outcome Report
  | .purchase c ts =>
    if ts.all good && adjusted c ts ≥ 0 then .ordinary (.purchase (cash (adjusted c ts)))
    else .needs property
  | .substitute source (some v) => .special (.substitution source (CheckFederalSale.purchase (.statutory v)))
  | .substitute _ none => .needs exception
  | .investmentUnit price parts =>
    if parts.sum == 0 then .needs value else
      .special (.components (parts.map (allocation (consideration price) parts.sum)))
  | .differentDigitalAssetsExchanged fair fee => .special (.digital fair fee)

def law : Facts → Outcome Report → Prop
  | .purchase c ts,y =>
    ((ts.all good = false ∨ basis c ts < 0) ∧ y = .needs property) ∨
    (ts.all good ∧ 0 ≤ basis c ts ∧ y = .ordinary (.purchase (cash (basis c ts))))
  | .substitute source amount,y =>
    (amount = none ∧ y = .needs exception) ∨
    (∃ v ∈ amount, y = .special (.substitution source v))
  | .investmentUnit price parts,y =>
    (parts.sum = 0 ∧ y = .needs value) ∨ (0 < parts.sum ∧ y = .special (.components
      (parts.map (fun p => cash (cents p * cents (consideration price) / cents parts.sum)))))
  | .differentDigitalAssetsExchanged fair fee,y => y = .special (.digital fair fee)

theorem agrees (x : Facts) (y : Outcome Report) : run x = y ↔ law x y := by
  cases x with
  | purchase c s =>
    have h := price_and_taxes c s
    simp only [run,law]
    grind
  | substitute code v => cases v <;> simp [run,law,CheckFederalSale.purchase] <;> exact eq_comm
  | investmentUnit c ps =>
    have h : allocation (consideration c) ps.sum =
        fun p => cash (cents p * cents (consideration c) / cents ps.sum) :=
      funext fun _ => by simp only [allocation,Rat.mul_comm]
    simp only [run,law,h]
    grind
  | differentDigitalAssetsExchanged _ _ => exact eq_comm

-- The §1.1001-1(b)(4) examples allocate three quarters of the
-- property tax to the buyer. A divisible-by-four period preserves
-- the example's fractions with an actual 2025 closing.
def split : CheckFederalTaxes.Sale :=
  ⟨⟨2025,1,1⟩,⟨2025,4,30⟩,⟨2025,1,31⟩,100000,false,.seller,false,false,0⟩

theorem contract_can_be_silent :
    run (.purchase ⟨5000000,0,[],0⟩ [⟨split,0⟩]) = .ordinary (.purchase ⟨4925000,1⟩) ∧
    run (.purchase ⟨5075000,0,[],0⟩ [⟨split,0⟩]) = .ordinary (.purchase ⟨5000000,1⟩) ∧
    run (.purchase ⟨5000000,0,[],0⟩ [⟨split,100000⟩]) = .ordinary (.purchase ⟨5025000,1⟩) ∧
    run (.substitute .gainsAndLossesP none) = .needs exception := by decide +kernel

end TaxLaw.CheckFederalAssetCost
