import TaxLaw.CheckCorporateMinimumScope
import TaxLaw.CheckCorporateLossThreshold
import TaxLaw.CheckCorporatePreferenceEdits

namespace TaxLaw.CheckCorporate
open Lean StatutoryCheck

namespace CorporateAMT

inductive EarningsType where
  | general | regulatedInvestmentCompany | realEstateInvestmentTrust | noncorporateTrust
  deriving Repr, ToJson, FromJson, DecidableEq

structure Income where
  allocationCents : Alt.Allocated
  earningsType : EarningsType
  incomeForSuspensionTestCents : Int
  allowableDisasterDeductionLine7aCents : Nat
  ordinaryAlternativeCarryoverCents : Nat
  suspensionExemptCarryoverLine7bCents : Nat
  deriving Repr, ToJson, FromJson

structure IncomeAmounts where
  beforeACE : Int
  aceChange : Int
  disasterLossCents : Nat
  carryoverAppliedCents : Nat
  alternativeCents : Int
  deriving Repr, ToJson, DecidableEq

def beforeLoss (p : Income) (n : Alt.CAEarnings) : IncomeAmounts :=
  let change := if p.earningsType == .general then n.current else 0
  let line6 := n.before + change
  let ordinary := if LossThreshold.companyThreshold p.incomeForSuspensionTestCents
    then 0 else p.ordinaryAlternativeCarryoverCents
  let used := min (p.suspensionExemptCarryoverLine7bCents + ordinary) (line6.toNat * 9 / 10)
  ⟨n.before,change,p.allowableDisasterDeductionLine7aCents,used,
    line6 - p.allowableDisasterDeductionLine7aCents - used⟩

def AvailableLoss (x : Income) := x.suspensionExemptCarryoverLine7bCents +
  (if x.incomeForSuspensionTestCents < 100000000 then x.ordinaryAlternativeCarryoverCents else 0)

def Alternative (p : Income) (n : Alt.CAEarnings) (v : IncomeAmounts) :=
  v.beforeACE = n.before ∧
  (p.earningsType ≠ .general → v.aceChange = 0) ∧
  (p.earningsType = .general → v.aceChange = n.current) ∧
  v.disasterLossCents = p.allowableDisasterDeductionLine7aCents ∧
  v.carryoverAppliedCents ≤ AvailableLoss p ∧
  10 * v.carryoverAppliedCents ≤ 9 * (v.beforeACE + v.aceChange).toNat ∧
  (v.carryoverAppliedCents = AvailableLoss p ∨
    10 * (v.carryoverAppliedCents+1) > 9 * (v.beforeACE + v.aceChange).toNat) ∧
  v.alternativeCents + v.carryoverAppliedCents + v.disasterLossCents = v.beforeACE + v.aceChange

theorem particular_member (p : Income) (n : Alt.CAEarnings) (v : IncomeAmounts) :
    beforeLoss p n = v ↔ Alternative p n v := by
  cases v
  by_cases g : p.earningsType = .general <;> by_cases tax : p.incomeForSuspensionTestCents < 100000000 <;>
    simp [beforeLoss,Alternative,AvailableLoss,LossThreshold.companyThreshold,g,tax] <;> grind

def localIncome (x : Income) := (ProtectedLaw.separateACE x.allocationCents).map (beforeLoss x)

def LocalIncome (x : Income) (v : IncomeAmounts) :=
  let d := x.allocationCents
  d.numerator ≤ d.denominator ∧ d.denominator > 0 ∧
    ∃ n : Alt.CAEarnings, n.before = Alt.portionCA d d.beforeACEWorld d.beforeACEHere ∧
      n.earnings = Alt.portionCA d d.aceWorld d.aceHere ∧
      n.current = California.Enterprise.aceAdjustment n.before n.earnings d.priorNetCaliforniaIncrease ∧
      (n.accumulated : Int) = d.priorNetCaliforniaIncrease + n.current ∧ Alternative x n v

theorem same_allocation (x : Income) (v : IncomeAmounts) :
    localIncome x = some v ↔ LocalIncome x v := by
  simp [localIncome,LocalIncome,Option.map_eq_some_iff,ProtectedLaw.local_first,particular_member]
  grind

/-- Exemption before annualization in cents and the point at which
    phase-out begins. A short-period AMTI is annualized under §443(d). -/
structure Relief where
  initialCents : Nat
  phaseOutStartCents : Nat
  deriving Repr, ToJson, FromJson, DecidableEq

def corporateExemption : Relief := ⟨4000000,15000000⟩
def onForm541 : Relief := ⟨6183000,23186800⟩

def taxable48 (p : Relief) (months income : Nat) :=
  48*income - (4*months*p.initialCents - (12*income - months*p.phaseOutStartCents))

/-- When 12·income/m exceeds the floor the initial exemption is
    reduced by one fourth of that excess. First phase out, then
    prorate by m/12. All three cases retain fractional cents. -/
def Taxable (p : Relief) (m a v : Nat) :=
  let floor := m*p.phaseOutStartCents
  let full := 4*m*p.initialCents
  (12*a ≤ floor ∧ v = 48*a - full) ∨
  (floor < 12*a ∧ 12*a ≤ floor + full ∧ v = 60*a - (floor + full)) ∨
  (floor + full < 12*a ∧ v = 48*a)

theorem exemption_by_slice (p : Relief) (m a v : Nat) :
    taxable48 p m a = v ↔ Taxable p m a v := by
  simp only [taxable48, Taxable]
  omega

structure Comparison where
  unitsPerDollar : Nat := 48000000
  tentativeUnits : Nat
  regularUnits : Nat
  additionalAMTUnits : Nat
  deriving Repr, ToJson, DecidableEq

def compareTaxes (p : Relief) (months amtiCents basicRate bankAnnualNetCents regularMillionths : Nat) : Comparison :=
  let t := taxable48 p months amtiCents * basicRate + 4 * months * 200 * bankAnnualNetCents
  let r := regularMillionths * 48
  ⟨48000000,t,r,t-r⟩

def Compared (p : Relief) (m a rate bankNet regular : Nat) (v : Comparison) :=
  v.unitsPerDollar = 48000000 ∧ v.regularUnits = 48 * regular ∧
  (∃ b, Taxable p m a b ∧ v.tentativeUnits = b * rate + 4 * m * 200 * bankNet) ∧
  v.additionalAMTUnits + v.regularUnits = max v.tentativeUnits v.regularUnits

theorem excess_only (p : Relief) (m a rate bankNet reg : Nat) (v : Comparison) :
    compareTaxes p m a rate bankNet reg = v ↔ Compared p m a rate bankNet reg v := by
  cases v
  simp [Compared, compareTaxes, ← exemption_by_slice]
  grind

theorem half_year_at_full_phaseout :
    taxable48 corporateExemption 6 15500000 = 15500000 * 48 ∧
    taxable48 corporateExemption 6 7500000 = 5500000 * 48 ∧
    taxable48 corporateExemption 6 2000000 = 0 := by decide +kernel

end CorporateAMT
end TaxLaw.CheckCorporate
