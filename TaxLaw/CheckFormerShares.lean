import TaxLaw.StatutoryCheck
import TaxLaw.StockRollover

namespace TaxLaw.CheckFormerShares
open Lean StatutoryCheck

/-- Direct original issues for cash. The remaining tests include redemptions
    and active business for substantially all of the relevant period. For
    the replacement the latter uses only its first six months. -/
structure Issue where
  domesticC : Bool
  peakGrossAssetsBefore : Nat
  grossAssetsIncludingProceeds : Nat
  payrollInCalifornia : Nat
  totalPayroll : Nat
  reportsAgreed : Bool
  remainingTests : Option Bool
  deriving Repr, ToJson, FromJson

def thresholds (p : Issue) : Bool :=
  p.domesticC && p.peakGrossAssetsBefore ≤ 50000000 && p.grossAssetsIncludingProceeds ≤ 50000000 &&
    5*p.payrollInCalifornia ≥ 4*p.totalPayroll && p.reportsAgreed

abbrev qualified (p : Issue) : Prop :=
  p.domesticC ∧ p.reportsAgreed ∧ max p.peakGrossAssetsBefore p.grossAssetsIncludingProceeds ≤ 50000000 ∧
    4*p.totalPayroll ≤ 5*p.payrollInCalifornia

theorem limits (p : Issue) : thresholds p = true ↔ qualified p := by
  simp [thresholds, qualified]
  grind

/-- One lot, no previously used purchase cost, other basis adjustments,
    short positions, ordinary income, or simultaneous exclusion. -/
structure Facts where
  issued : Date
  sold : Date
  bought : Date
  soldReplacement : Date
  noncorporateSeller : Bool
  election : Bool
  original : Issue
  replacement : Issue
  priorBasis : Nat
  priorProceeds : Nat
  cost : Nat
  finalProceeds : Nat
  deriving Repr, ToJson, FromJson

structure Effect where
  deferred : Nat
  basis : Nat
  gainOrLoss : Int
  additionalDays : Nat
  totalHoldingDays : Nat
  deriving Repr, ToJson, DecidableEq

def effect (x : Facts) (d : Nat) : Effect :=
  let b := x.cost - d
  let t := if d = 0 then 0 else civilDay x.sold - civilDay x.issued
  ⟨d, b, (x.finalProceeds : Int) - b, t, civilDay x.soldReplacement - civilDay x.bought + t⟩

def canElect (x : Facts) : Bool :=
  x.election && x.noncorporateSeller && 19930810 < x.issued.stamp &&
    19970805 < x.sold.stamp && x.sold.stamp < 20130101 &&
    (ISO.afterMonths x.issued 6).stamp < x.sold.stamp && Roll.window x.sold x.bought

abbrev windowAndElection (x : Facts) : Prop :=
  x.noncorporateSeller ∧ x.election ∧ x.issued.stamp > 19930810 ∧
    x.sold.stamp ≥ 19970806 ∧ x.sold.stamp ≤ 20121231 ∧
    x.sold.stamp > (ISO.afterMonths x.issued 6).stamp ∧
    civilDay x.bought ≥ civilDay x.sold ∧ civilDay x.bought - civilDay x.sold ≤ 59

def valid (x : Facts) : Bool :=
  x.issued.valid && x.sold.valid && x.bought.valid && x.soldReplacement.valid &&
    x.issued.stamp ≤ x.sold.stamp && x.sold.stamp ≤ x.soldReplacement.stamp &&
    x.bought.stamp ≤ x.soldReplacement.stamp &&
    x.original.payrollInCalifornia ≤ x.original.totalPayroll &&
    x.replacement.payrollInCalifornia ≤ x.replacement.totalPayroll

def decision (x : Facts) : Outcome Effect :=
  if !valid x then .needs "Check chronology and payroll amounts"
  else if x.soldReplacement.year != 2025 then .outside
  else if !(ISO.afterMonths x.issued 6).valid then .needs "Review the six-month anniversary"
  else if !canElect x then .ordinary (effect x 0)
  else if x.sold.year < 2008 then .needs "Establish the pre-2008 California rules"
  else if !thresholds x.original || !thresholds x.replacement ||
      x.original.remainingTests == some false || x.replacement.remainingTests == some false then
    .ordinary (effect x 0)
  else if x.original.remainingTests.isNone || x.replacement.remainingTests.isNone ||
      x.original.totalPayroll == 0 || x.replacement.totalPayroll == 0 then
    .needs "Check payroll and the remaining former section 18152.5 requirements"
  else
    let d := Roll.postpone (x.priorProceeds-x.priorBasis) x.priorProceeds x.cost
    if d = 0 then .ordinary (effect x 0) else .special (effect x d)

/-- Ordered reduction in former §18038.5(b)(3), with (b)(4) applied to
    qualification. §18036.5 prints (b)(4). The effect is conditional on
    this reading and on the scope of the assumed facts. -/
def reading (x : Facts) (y : Outcome Effect) : Prop :=
  if ¬valid x then y = .needs "Check chronology and payroll amounts"
  else if x.soldReplacement.year ≠ 2025 then y = .outside
  else if ¬(ISO.afterMonths x.issued 6).valid then y = .needs "Review the six-month anniversary"
  else if ¬windowAndElection x then y = .ordinary (effect x 0)
  else if x.sold.year < 2008 then y = .needs "Establish the pre-2008 California rules"
  else if ¬qualified x.original ∨ ¬qualified x.replacement ∨
      x.original.remainingTests = some false ∨ x.replacement.remainingTests = some false then
    y = .ordinary (effect x 0)
  else if x.original.remainingTests = none ∨ x.replacement.remainingTests = none ∨
      x.original.totalPayroll = 0 ∨ x.replacement.totalPayroll = 0 then
    y = .needs "Check payroll and the remaining former section 18152.5 requirements"
  else
    let d := min x.priorProceeds x.cost - x.priorBasis
    if d = 0 then y = .ordinary (effect x 0) else y = .special (effect x d)

theorem eligibility (x : Facts) (h : valid x) :
    canElect x = true ↔ windowAndElection x := by
  have hs : x.sold.valid := by simp [valid] at h; grind
  have upper : x.sold.stamp < 20130101 ↔ x.sold.stamp ≤ 20121231 := by
    simp [California.Date.valid] at hs
    unfold California.Date.stamp
    split at hs <;> (try split at hs) <;> omega
  simp [canElect, Roll.window, windowAndElection, upper]
  grind

theorem amount (p b c : Nat) : Roll.postpone (p-b) p c = min p c - b := by
  unfold Roll.postpone
  omega

theorem agrees (x : Facts) (y : Outcome Effect) : decision x = y ↔ reading x y := by
  by_cases h : valid x
  · simp [decision,reading,h,amount,← eligibility x h,← limits]
    grind
  · simp [decision,reading,h,eq_comm]

theorem carry (x : Facts) (e : Effect) (h : decision x = .special e) :
    e.deferred > 0 ∧ e.basis + e.deferred = x.cost ∧
    e.gainOrLoss = (x.finalProceeds : Int) - x.cost + e.deferred ∧
    e.additionalDays = civilDay x.sold - civilDay x.issued := by
  simp only [decision,amount] at h
  have le : min x.priorProceeds x.cost - x.priorBasis ≤ x.cost := by omega
  have he : e = effect x (min x.priorProceeds x.cost - x.priorBasis) ∧
      min x.priorProceeds x.cost - x.priorBasis ≠ 0 := by grind
  rw [he.1]
  simp only [effect,he.2,↓reduceIte,Int.natCast_sub le]
  grind

def issuer : Issue := ⟨true,45000000,50000000,80000,100000,true,some true⟩
def decemberSale : Facts :=
  ⟨⟨2012,6,29⟩, ⟨2012,12,31⟩, ⟨2013,2,28⟩, ⟨2025,2,28⟩,
    true,true,issuer,issuer,45000,125000,100000,135000⟩

theorem boundaries :
    decision decemberSale = .special ⟨55000,45000,90000,185,4568⟩ ∧
    decision { decemberSale with bought := ⟨2013,3,1⟩ } = .ordinary ⟨0,100000,35000,0,4382⟩ ∧
    decision { decemberSale with sold := ⟨2013,1,1⟩ } = .ordinary ⟨0,100000,35000,0,4383⟩ ∧
    decision { decemberSale with sold := ⟨2012,12,29⟩, bought := ⟨2012,12,29⟩ } =
      .ordinary ⟨0,100000,35000,0,4444⟩ ∧
    decision { decemberSale with original := { issuer with payrollInCalifornia := 79999 } } =
      .ordinary ⟨0,100000,35000,0,4383⟩ := by decide +kernel

def legacy := rule reading decision agrees decemberSale

end TaxLaw.CheckFormerShares
