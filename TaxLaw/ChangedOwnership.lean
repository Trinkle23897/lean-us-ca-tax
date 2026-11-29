import TaxLaw.PurchasedLosses

namespace TaxLaw.Reorg
open Lean

/-- First potential §382 change, calendar year 2025. Only one
    available pre-2018 NOL vintage. Ratable default allocation.
    No capital/interest carry, bankruptcy, other taxable acquisitions,
    §383 credits, §384 or built-in items. No prior or newer change. -/
structure PurchasedLoss where
  firm : Corp.Corporation2025
  changeDay : California.Date
  valueImmediatelyBeforeAfterAdjustments : Nat
  holders : List Shift
  lossVintage : Nat
  federalCarried : Nat
  stateCarried : Nat
  stateAMTCarried : Nat
  continuedBusiness : Bool
  entirePeriodsQualifiedHoldersEquityValueAndNoExceptionsConfirmed : Bool
  deriving Repr, FromJson, ToJson

def periodBefore (d : California.Date) := civilDay d+1-civilDay ⟨2025,1,1⟩

def measured (l : PurchasedLoss) (income : Nat) : LimitYear :=
  let through := periodBefore l.changeDay
  ⟨true,l.holders,l.valueImmediatelyBeforeAfterAdjustments,exemptRate l.changeDay.month,
    min income (DRD.ratio through 365 income),365-through,365,0,0,0,!l.continuedBusiness,
    false,false,false,false⟩

structure Offset where
  underLimitation : Bool
  income : Nat
  onOrBefore : Nat
  annualProration : Option Nat
  usable : Nat
  balanceBeforeExpiration : Nat
  unusedLimitation : Nat
  deriving Repr, ToJson, DecidableEq

def offset (t : LimitYear) (ca : Bool) (avail income independentCap : Nat) :=
  let bound := limited ca t
  let allow := allowance t
  let upTo := min income independentCap
  let used := min avail (if bound then min upTo (t.uncoveredBeforeOrOnChange+allow) else upTo)
  Offset.mk bound income t.uncoveredBeforeOrOnChange (if bound then some allow else none)
    used (avail-used) (if bound then allow-(used-t.uncoveredBeforeOrOnChange) else 0)

theorem both_caps (t : LimitYear) (ca : Bool) (avail income other : Nat) :
    let s := offset t ca avail income other
    s.usable+s.balanceBeforeExpiration = avail ∧ s.usable ≤ min income other ∧
      (s.underLimitation → s.usable-t.uncoveredBeforeOrOnChange+s.unusedLimitation = allowance t) := by
  cases h : limited ca t <;> simp only [offset,h,Bool.false_eq_true,↓reduceIte,false_implies,
    true_implies,and_true] <;> omega

structure LossOutcome where
  aggregateIncreaseMillionths : Nat
  rateHundredths : Nat
  daysAfterChange : Nat
  us : Offset
  state : Offset
  stateAlternative : Offset
  company : Corp.Both
  deriving Repr, ToJson

def resetCapital (l : PurchasedLoss) : Except String LossOutcome := do
  let f := l.firm
  let ca := f.state
  let names := l.holders.map Shift.holder
  if !l.entirePeriodsQualifiedHoldersEquityValueAndNoExceptionsConfirmed || !Payout.commonC f ||
      l.lossVintage < 2008 || l.lossVintage ≥ 2018 || l.holders.isEmpty ||
      !l.changeDay.valid2025 || names.eraseDups.length != names.length ||
      (l.holders.map Shift.onTest).sum > 1000000 ||
      l.holders.any (fun s => s.lowInTestPeriod > s.onTest) || !f.us.losses.isEmpty ||
      ca.ordinaryNOL+ca.eligibleDisaster+ca.eligibleAMTNOL+ca.eligibleAMTDisaster > 0 ||
      ca.amtAdjustmentAfterSourcing != 0 || ca.aceDifferenceAfterSourcing != 0 then
    throw "Review test period, attribution, prior changes, NOLs, built-in items and §382 special rules"
  let gross ← Corp.calculate f
  if gross.protectedTrade || gross.classification == .exempt then
    throw "Corporation must be currently taxable"
  let income := gross.caBeforeLoss.toNat
  let st := measured l income
  let cap := if gross.caNOLSuspended then 0 else income
  let s := offset st true l.stateCarried income cap
  let alt := offset st true l.stateAMTCarried income (min cap ((9*income+5)/10))
  let m := {f with state := {ca with ordinaryNOL := s.usable,eligibleAMTNOL := alt.usable}}
  let preliminary ← Corp.calculate m
  let base := preliminary.federal.beforeLoss.toNat
  let u := offset (measured l base) false l.federalCarried base base
  let q ← Corp.calculate {m with us := {m.us with losses := [⟨l.lossVintage,u.usable⟩]}}
  if q.federal.loss.old != u.usable || q.california.taxable.toNat+s.usable != income ||
     q.california.amti.toNat+alt.usable != income then
    throw "Ownership limit does not reconcile with the entity return"
  return ⟨increases l.holders,exemptRate l.changeDay.month,365-periodBefore l.changeDay,u,s,alt,q⟩

def changeTest (shift : Nat) (profit := 800000) : PurchasedLoss :=
  ⟨{Cases.company with operatingProfit := profit},⟨2025,4,18⟩,4500000,
     [⟨1,0,350000⟩,⟨2,50000,shift-300000⟩],2017,700000,700000,700000,true,true⟩

theorem exactly_fifty :
    change (changeTest 500000).holders = false ∧ change (changeTest 500001).holders = true :=
  by decide +kernel

end TaxLaw.Reorg
