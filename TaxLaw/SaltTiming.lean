import TaxLaw.SaltKinds
namespace TaxLaw.OptionalSales
open Lean
open SALT

-- §164(b)(6), last sentence. Supplied tax-year starts may be
-- different from January 1. For timing of the aggregate limit only.
def paymentDate (stateLocalIncome : Bool) (paidYearBegan taxYearBegan : Nat)
    (paid imposedLast : Date) :=
  if stateLocalIncome && paidYearBegan < 2018 && 2018 ≤ taxYearBegan then imposedLast else paid

theorem prepayment (a b : Nat) (p q : Date) (u : a < 2018) (v : 2018 ≤ b) :
    paymentDate true a b p q = q ∧ paymentDate false a b p q = p := by simp [paymentDate,u,v]

inductive Liability where
  | buyer | seller | neither (sellerAtLien : Option Bool)
  deriving ToJson,Repr,FromJson

def sellerLiable : Liability → Option Bool
  | .buyer => some false | .seller => some true | .neither l => l

def onClosing (x : SALT.Transfer) (s : Liability) (cash election461c : Bool) (never : Nat) :=
  (sellerLiable s).map fun b => SALT.federal
    (.dayAllocation {x with sellerLiableOrHeldWhenLienIfNeither := b} cash election461c never)

theorem lien (x : SALT.Transfer) (e : Bool) (n : Nat) :
    onClosing x (.neither none) true e n = none ∧
    onClosing x (.neither (some (!x.isSeller))) true e n =
      some (.transfer (SALT.days x) (sellerPart x) (buyerPart x) (some x.sale) 0) := by
  unfold onClosing; simp [sellerLiable,federal,imputedPayment,deemedAccrual,SALT.days,sellerPart,buyerPart,earlier]

theorem accrue_portion (x : SALT.Transfer) (e : Bool) (n : Nat) :
    SALT.federal (.dayAllocation x false e n) =
      .transfer (SALT.days x) (sellerPart x) (buyerPart x) none
        (if e then 0 else min (prorated x) n) := by cases e <;> rfl

-- §164(b)(4). Only the taxes attributable to includible transfers
-- belong here. The deadline includes valid extensions.
structure Distribution where
  tax2601OnIncludibleTransfer : Nat
  formerState2604OnIncludibleTransfer : Nat
  accumulation666 : Bool
  termination : Bool
  lastDistributeeYearOfTransfer : Date
  lastTrustYearOfTransfer : Date
  extendedDeadline : Date
  paid : Date
  deriving Repr,ToJson,FromJson

def assessGST (d : Distribution) :=
  let n := d.tax2601OnIncludibleTransfer+d.formerState2604OnIncludibleTransfer
  SALT.federal (.distribution n d.accumulation666 (d.paid.stamp ≤ d.extendedDeadline.stamp))

def asOf (d : Distribution) :=
  if d.termination then d.lastTrustYearOfTransfer else d.lastDistributeeYearOfTransfer

def statutoryDate (d : Distribution) : Option Date :=
  match assessGST d with
  | .gst _ true => some (asOf d)
  | _ => none

theorem distribution_timing (d : Distribution) (day : Date) :
    statutoryDate d = some day ↔ ¬d.accumulation666 ∧
      d.paid.stamp ≤ d.extendedDeadline.stamp ∧ day = asOf d := by
  simp only [statutoryDate,assessGST,SALT.federal]
  cases d.accumulation666 <;> by_cases h : d.paid.stamp ≤ d.extendedDeadline.stamp <;> simp [h] <;> grind

theorem gst_exception (d : Distribution) :
    (d.accumulation666 → assessGST d = .gst 0 false) ∧
    (d.accumulation666 = false →
      assessGST d = .gst (d.tax2601OnIncludibleTransfer+d.formerState2604OnIncludibleTransfer)
        (d.paid.stamp ≤ d.extendedDeadline.stamp)) := by
  unfold assessGST SALT.federal; grind
end TaxLaw.OptionalSales
