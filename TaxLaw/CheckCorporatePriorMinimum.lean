import TaxLaw.CheckCorporateMinimumCalculation
import TaxLaw.CompanyCreditOrder

namespace TaxLaw.CheckCorporate
open Lean StatutoryCheck

namespace PriorMinimum

open CorporateAMT (Account Track)

structure Period where
  began : California.Date
  netMinimumImposedCents : Nat
  exclusionItemsOnlyNetMinimumCents : Nat
  creditAllowableCents : Nat
  deriving Repr, ToJson, FromJson

structure History where
  claimedPeriodBegan : California.Date
  priorPeriods : List Period
  otherCreditsAtTheirLegallyAllowedAmountsCents : List (Conform.Credit × Nat)
  furtherStatutoryUseLimitCents : Option Nat
  deriving Repr, ToJson, FromJson

def periodAmount (trust : Bool) (asOf : Nat) (x : Period) : Int :=
  if x.began.stamp < asOf && x.began.year ≥ 1987 then
    (x.netMinimumImposedCents : Int) - (if trust then x.exclusionItemsOnlyNetMinimumCents else 0)
      - x.creditAllowableCents else 0

def Available (t : Bool) (h : History) :=
  let years := h.priorPeriods.filter (fun p => p.began.year ≥ 1987 && p.began.stamp < h.claimedPeriodBegan.stamp)
  let sum := fun f : Period → Nat => (years.map f).sum
  sum Period.netMinimumImposedCents -
     (sum Period.creditAllowableCents + (if t then sum Period.exclusionItemsOnlyNetMinimumCents else 0))

theorem no_corporate_reset (t : Bool) (h : History) :
    (h.priorPeriods.map (periodAmount t h.claimedPeriodBegan.stamp)).sum.toNat = Available t h := by
  have calcAmount (start : Nat) (ps : List Period) :
      let rows := ps.filter (fun p => p.began.year ≥ 1987 && p.began.stamp < start)
      (ps.map (periodAmount t start)).sum =
       ((rows.map Period.netMinimumImposedCents).sum : Int) - (rows.map Period.creditAllowableCents).sum -
          (if t then (rows.map Period.exclusionItemsOnlyNetMinimumCents).sum else 0) := by
    induction ps with
    | nil => simp
    | cons p ps ih =>
      by_cases e : p.began.year ≥ 1987 <;> by_cases a : p.began.stamp < start <;>
        cases t <;> simp [e,a,periodAmount] at * <;> omega
  rw [calcAmount]
  unfold Available
  dsimp
  cases t <;> simp <;> omega

def ahead (c : Conform.Credit) :=
  c.code != "23036.5" && Conform.rank true c < 3

def DeductFirst (c : Conform.Credit) :=
  c.code ∉ ["23453","23698.1","23036.5","18662"] ∧ ¬ConstructionLaw.underFloor (2025,c)

theorem exclude_later_credits (c : Conform.Credit) : ahead c ↔ DeductFirst c := by
  simp [ahead,DeductFirst,Conform.rank,ConstructionLaw.permission_2025]
  grind

def readyHistory (x : Account) (h : History) :=
  let began := h.claimedPeriodBegan
  began.valid && h.priorPeriods.all (fun p => p.began.valid) &&
    decide (h.priorPeriods.map (·.began.stamp)).Nodup &&
    match x with
    | .franchise y | .income y => began == y.minimum.contact.year.first
    | .unrelated _ => true

def franchiseMinimum : Account → Nat
  | .franchise y | .income y => floorDollars y.minimum
  | .unrelated _ => 0

structure Amounts where
  unitsPerDollar : Nat
  broughtForwardUnits : Nat
  usableUnits : Nat
  remainingUnits : Nat
  deriving Repr, ToJson, DecidableEq

def preceding (h : History) :=
  ((h.otherCreditsAtTheirLegallyAllowedAmountsCents.filter (fun c => ahead c.1)).map Prod.snd).sum

def limitedCredit (a : Account) (v : CorporateAMT.Liability) (h : History) : Option Amounts :=
  if !readyHistory a h then none else
    let periods := h.priorPeriods.map (periodAmount (v.track == .unrelatedTrust) h.claimedPeriodBegan.stamp)
    let before := periods.sum.toNat * 480000
    let tax := v.minimum.tax
    let room := tax.regularUnits - preceding h * 480000 - max tax.tentativeUnits (franchiseMinimum a * 48000000)
    let other := h.furtherStatutoryUseLimitCents.map (· * 480000)
    let used := min (min before room) (other.getD before)
    some ⟨48000000,before,used,before-used⟩

def Allowed (a : Account) (v : CorporateAMT.Liability) (h : History) (e : Amounts) :=
  let tax := v.minimum.tax
  let after := tax.regularUnits - 480000 * preceding h
  let statutory := after - tax.tentativeUnits
  let floor := after - 48000000 * franchiseMinimum a
  let other := (h.furtherStatutoryUseLimitCents.map (· * 480000)).getD e.broughtForwardUnits
  readyHistory a h ∧ e.unitsPerDollar = 48000000 ∧
    e.broughtForwardUnits = 480000 * Available (v.track == .unrelatedTrust) h ∧
    e.usableUnits + e.remainingUnits = e.broughtForwardUnits ∧
    e.usableUnits ≤ statutory ∧ e.usableUnits ≤ floor ∧ e.usableUnits ≤ other ∧
    (e.remainingUnits = 0 ∨ e.usableUnits = statutory ∨ e.usableUnits = floor ∨ e.usableUnits = other)

theorem maximal_credit (a : Account) (v : CorporateAMT.Liability) (h : History) (e : Amounts) :
    limitedCredit a v h = some e ↔ Allowed a v h e := by
  cases e
  simp [limitedCredit, Allowed, no_corporate_reset, Nat.mul_comm]
  grind

def gap := "核实各期开始日、1987 年起完整的逐期最低税与可抵金额、其他先扣抵免和法定限额"

def credit (q : CorporateAMT.Return × Option History) : Outcome Amounts :=
  match CorporateAMT.minimumTax q.1 with
  | .outside => .outside
  | .needs premise => .needs premise
  | .ordinary v => finding gap (q.2.bind (limitedCredit q.1.subject v))
  | .special v =>
    match q.2.bind (limitedCredit q.1.subject v) with
    | none => .needs gap
    | some r => .special r

def Completed (q : CorporateAMT.Return × Option History) (v : CorporateAMT.Liability) (e : Amounts) :=
  ∃ h, q.2 = some h ∧ Allowed q.1.subject v h e

def Current (q : CorporateAMT.Return × Option History) (y : Outcome Amounts) :=
  ∃ c, CorporateAMT.Imposed q.1 c ∧
    match c with
    | .outside => y = .outside
    | .needs problem => y = .needs problem
    | .ordinary v => Finding gap (Completed q v) y
    | .special v => (∃ e, Completed q v e ∧ y = .special e) ∨
        (¬ (∃ e, Completed q v e) ∧ y = .needs gap)

theorem track_history (q : CorporateAMT.Return × Option History) (y : Outcome Amounts) :
    credit q = y ↔ Current q y := by
  have result (v : CorporateAMT.Liability) (e : Amounts) :
      q.2.bind (limitedCredit q.1.subject v) = some e ↔ Completed q v e := by
    simp [Completed,Option.bind_eq_some_iff,maximal_credit]
  simp only [Current,←CorporateAMT.tentative_less_regular,credit]
  cases CorporateAMT.minimumTax q.1 with
  | outside | needs _ => simp [eq_comm]
  | ordinary v => simp [found (result v)]
  | special v =>
    simp only [←result]
    cases m : q.2.bind (limitedCredit q.1.subject v) <;> simp [m,eq_comm]

def before2023 : History :=
  ⟨⟨2025,1,1⟩,[⟨⟨2018,6,1⟩,250000,210000,0⟩, ⟨⟨2018,12,1⟩,0,0,50000⟩],
    [(⟨"23609",false,false,true,false⟩,600000)],none⟩
def availableNow : CorporateAMT.Return :=
  let x := CorporateAMT.financialDetails
  let i := {x.income with allocationCents := ⟨1,1,10000000,0,10000000,0,0⟩}
  {CorporateAMT.bankExample with current := some {x with income := i}}

def priorTax := rule Current credit track_history (availableNow,some before2023)

theorem short_periods_are_separate :
    credit (availableNow,some before2023) = .ordinary ⟨48000000,96000000000,96000000000,0⟩ ∧
    credit (CorporateAMT.bankExample,some before2023) = .ordinary ⟨48000000,96000000000,0,96000000000⟩ ∧
    credit (availableNow,some {before2023 with priorPeriods := before2023.priorPeriods ++ before2023.priorPeriods}) =
      .needs gap := by decide +kernel

end PriorMinimum
end TaxLaw.CheckCorporate
