import California.Equity
import TaxLaw.Retained

namespace TaxLaw.Corp
open Lean

/-! Calendar year 2025. Ordinary domestic C corporation. No insurance,
    farming, §250, §199A, consolidated returns, §382 or credit ordering
    outside the specified FTC. Losses are available after other limitations. -/
structure Loss where
  year : Nat
  remaining : Nat
  deriving Repr, ToJson, FromJson

def lossBucket (losses : List Loss) (post : Bool) :=
  ((losses.filter (fun l => l.year < 2025 &&
    (if post then l.year ≥ 2018 else 2005 ≤ l.year && l.year < 2018))).map Loss.remaining).sum

def eighty (amount : Nat) := (4*amount + 2)/5

structure Deducted where
  old : Nat
  recent : Nat
  taxable : Nat
  deriving ToJson, Repr

def applyNOL (base old recent : Nat) : Deducted :=
  let pre := min base old
  let post := min recent (eighty (base-pre))
  ⟨pre,post,base-pre-post⟩

theorem nol_priority (base old recent : Nat) :
    let x := applyNOL base old recent
    x.old + x.recent + x.taxable = base ∧ x.old ≤ old ∧ x.recent ≤ recent ∧
    5*x.recent ≤ 4*(base-x.old) + 2 ∧ (base ≤ old → x.recent = 0 ∧ x.taxable = 0) := by
  simp only [applyNOL, eighty]; omega

/-- §59(k). Full method. Each short year is annualized without truncation.
    27720 is divisible by every valid month count. Amounts are §52
    aggregated AFSI BEFORE FSNOL, including all specified adjustments. -/
structure Annual where
  months : Nat
  afsi : Int
  includingForeignParentedGroup : Int
  grossReceipts : Nat
  deriving ToJson, FromJson, Repr

def scale (months : Nat) := (27720*12)/months

theorem exact_annualization (m : Nat) (lo : 0 < m) (hi : m ≤ 12) :
    scale m * m = 27720*12 := by
  have h : m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 ∨
      m = 8 ∨ m = 9 ∨ m = 10 ∨ m = 11 ∨ m = 12 := by omega
  rcases h with h|h|h|h|h|h|h|h|h|h|h|h <;> subst m <;> decide

structure Group where
  /-- First year including predecessors, 2020 if formed before 2020. -/
  start : Nat
  /-- Consecutive years from start to 2024 in chronological order. -/
  history : List Annual
  foreignParented : Bool
  /-- First year covered by an externally established §59(k)(1)(C) determination. -/
  releasedFrom : Option Nat
  deriving ToJson, FromJson, Repr

def span (g : Group) (endYear : Nat) :=
  let prev := g.history.take (endYear+1-g.start)
  prev.drop (prev.length - 3)

def threshold (foreign : Bool) (world domestic count : Int) : Bool :=
  count > 0 && (if foreign then
    world > 1000000000*count && domestic ≥ 100000000*count
    else domestic > 1000000000*count)

theorem foreign_tests (world domestic den : Int) :
    threshold true world domestic den = true ↔
      den > 0 ∧ world > 1000000000*den ∧ domestic ≥ 100000000*den := by
  simp [threshold]

theorem billion_boundary (world den : Int) :
    threshold false world (1000000000*den) den = false := by simp [threshold]

def historical (g : Group) (year : Nat) : Bool :=
  let rows := span g year
  let worldwide := (rows.map fun a => a.includingForeignParentedGroup * (scale a.months : Int)).sum
  let us := (rows.map fun a => a.afsi * (scale a.months : Int)).sum
  year ≥ g.start && year > g.releasedFrom.getD 0 &&
    threshold g.foreignParented worldwide us (rows.length * 27720)

def applicable (g : Group) := [2022,2023,2024].any (historical g)

theorem lookback (g : Group) : applicable g = true ↔
    historical g 2022 = true ∨ historical g 2023 = true ∨ historical g 2024 = true := by
  simp [applicable]

theorem after_release (g : Group) (y r : Nat) (known : g.releasedFrom = some r) (hr : y ≤ r) :
    historical g y = false := by simp [historical, known, Nat.not_lt.mpr hr]

def tentative (applies : Bool) (adjustedBooks : Int) (loss credit : Nat) : Nat :=
  if applies then
    let base := adjustedBooks.toNat
    let after := base - min loss (eighty base)
    (15*after+50)/100-credit
  else 0

theorem outside_camt (profit : Int) (nol ftc : Nat) :
    tentative false profit nol ftc = 0 := by rfl

/-- §59A: group-adjusted inputs. 2025 has 10%, increased by one point
    for the §59A(b)(2) bank/dealer class. No §38 or other protected credits.
    Net translation of the BEAT NOL adjustment must be supplied. -/
structure Erosion where
  bankDealerClass : Bool
  benefits : Nat
  denominator : Nat
  nolBenefit : Nat
  deriving ToJson, FromJson, Repr

def largeReceipts (g : Group) : Bool :=
  let w := span g 2024
  !w.isEmpty && (w.map fun a => a.grossReceipts * scale a.months).sum ≥
    500000000 * (w.length * 27720)

def beatSubject (large : Bool) (e : Erosion) : Bool :=
  large && e.denominator > 0 &&
    100*e.benefits ≥ (if e.bankDealerClass then 2 else 3)*e.denominator

def beat (large : Bool) (e : Erosion) (ti : Int) (netRegular : Nat) : Nat :=
  if beatSubject large e then
    let modified := (ti + e.benefits + e.nolBenefit).toNat
    ((if e.bankDealerClass then 11 else 10)*modified + 50)/100 - netRegular
  else 0

theorem erosion_exceptions (e : Erosion) (ti : Int) (reg : Nat) :
    beat false e ti reg = 0 ∧ (e.denominator = 0 → beat true e ti reg = 0) := by
  simp [beat, beatSubject]; intro h; simp [h]

def additional (tmt regular erosion : Nat) := tmt - (regular + erosion)

theorem camt_over_beat (tmt regular erosion : Nat) :
    regular + erosion + additional tmt regular erosion = max (regular + erosion) tmt ∧
    (0 < additional tmt regular erosion ↔ tmt > regular + erosion) := by
  unfold additional; omega

/-- §11(c) lists three substitute regimes. Foreign status is independent
    and requires the §882 analysis for both §11 and §55. -/
inductive Regime where
  | ordinary | savings594 | insuranceL | investmentM | exemptElsewhere | noncorporate
  deriving DecidableEq, Repr, ToJson, FromJson

structure Liability where
  regime : Regime := .ordinary
  domestic : Bool := true
  deriving DecidableEq, Repr, ToJson, FromJson

def specialReturn := "Use the applicable special return. This model only combines ordinary domestic C corporations."

def validateLiability (s : Liability) : Except String Unit :=
  if s.domestic && s.regime == .ordinary then .ok () else .error specialReturn

structure Federal where
  liability : Liability := {}
  group : Group
  losses : List Loss
  adjustedFinancialIncome : Int
  eligibleBookLoss : Nat
  regularFTC : Nat
  camtFTC : Nat
  erosion : Erosion
  retained : Option Retained.Facts := none
  deriving FromJson, ToJson, Repr

def validate (x : Federal) : Except String Unit := do
  validateLiability x.liability
  if let some a := x.retained then Retained.validate a
  let g := x.group
  if g.start < 2020 || g.start > 2025 || g.start + g.history.length != 2025 ||
      g.history.any (fun r => r.months = 0 || r.months > 12) ||
      g.releasedFrom.any (fun y => y < 2023 || y > 2025) then
    throw "Provide complete §52 and §59(k) group history since 2020 or formation"
  if x.losses.any (fun l => l.year < 2005 || l.year ≥ 2025) ||
      (x.losses.map Loss.year).eraseDups.length != x.losses.length then
    throw "Review expired, duplicate or current-year NOL"
  if x.erosion.benefits > x.erosion.denominator ||
      (g.history.isEmpty && x.erosion.benefits > 0) then
    throw "Review BEAT group or denominator"

structure FederalTax where
  beforeLoss : Int
  loss : Deducted
  regular : Nat
  foreignCredit : Nat
  beat : Nat
  camtApplicable : Bool
  tentative : Nat
  addedCAMT : Nat
  retained : Option Retained.Result
  netTax : Nat
  deriving Repr, ToJson

def federal (profit : Int) (u : Federal) : FederalTax :=
  let nol := applyNOL profit.toNat (lossBucket u.losses false) (lossBucket u.losses true)
  let regular := (California.Equity.federal1120 nol.taxable).toNat
  let ftc := min regular u.regularFTC
  let reg := regular-ftc
  let applies := applicable u.group
  let e := beat (largeReceipts u.group) u.erosion (profit - nol.old - nol.recent) reg
  let t := tentative applies u.adjustedFinancialIncome u.eligibleBookLoss u.camtFTC
  let k := additional t reg e
  let main := reg+e+k
  let extra := u.retained.map (fun f => Retained.compute f profit main)
  ⟨profit, nol, regular, ftc, e, applies, t, k, extra, main + (extra.map (·.tax)).getD 0⟩

theorem supplementary_only (n : Int) (u : Federal) (f : Retained.Facts) :
    let baseline := federal n {u with retained := none}
    let withExtra := federal n {u with retained := some f}
    withExtra.netTax = baseline.netTax + (Retained.compute f n baseline.netTax).tax ∧
      withExtra.addedCAMT = baseline.addedCAMT ∧ withExtra.beat = baseline.beat := by
  simp only [federal, Option.map_some, Option.map_none, Option.getD, Nat.add_zero, and_self]

theorem minimum_guarantee (n : Int) (u : Federal) :
    (federal n u).tentative ≤ (federal n u).netTax := by
  simp only [federal, additional]; omega
end TaxLaw.Corp
