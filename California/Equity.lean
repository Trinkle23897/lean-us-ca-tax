import California.Combined
import California.Enterprise
import California.Year
import LegalProofs.USTax.Entity.Corp

namespace California.Equity
open Lean Legal.USTax.Entity

/-- Ordinary domestic C corporation. Federal taxable income after allowable
    taxes and all other adjustments is a separate input. No CAMT, foreign,
    consolidated, special taxes or federal credits. Whole dollar election. -/
def federal1120 (taxable : Nat) := percent taxable 21

theorem federal_rounding (n : Nat) :
    corpTax n ≤ federal1120 n ∧ federal1120 n ≤ corpTax n + 1 := by
  unfold corpTax federal1120 percent nearest
  omega

structure Company where
  federalTaxable : Nat
  california : Enterprise.Corporation
  deriving FromJson, ToJson

structure CompanyLine where
  federal : Int
  california : Enterprise.CorporateLine
  netTax : Int
  deriving ToJson

def company (c : Company) : CompanyLine :=
  let us := federal1120 c.federalTaxable
  let ca := Enterprise.corporate c.california
  ⟨us, ca, us + ca.tax⟩

/-- One lot, one issuer, gain net of basis. No gifts, holding period
    tacking, disparities in taxable basis, elections or rollover. Eligibility
    other than the two date tests and issuer cap is a supplied fact. -/
structure Sale where
  acquired : Date
  sold : Date
  gain : Nat
  adjustedBasisForLimit : Nat
  priorUsed : Nat
  remainingConditionsVerified : Bool
  deriving FromJson, ToJson

/-- Reject 29 February acquisitions requiring an anniversary convention. -/
def eligibleDates (buy sell : Date) : Bool :=
  (Date.mk 2025 buy.month buy.day).valid2025 && sell.valid2025 &&
    buy.stamp ≥ 20100928 && sell.stamp > buy.stamp + 50000

/-- In the upstream integer API 6 stands for more than five years.
    Only pass it after checking the exact anniversary above. -/
def oldSplit (s : Sale) (separate : Bool) : QsbsSplit :=
  qsbsSplit {
    gain := s.gain, newStock := false, heldYears := 6,
    basisSold := s.adjustedBasisForLimit, priorUsed := s.priorUsed, separate }

theorem old_split_balances (s : Sale) (separate : Bool) :
    let a := oldSplit s separate
    0 ≤ a.excluded ∧ 0 ≤ a.ltcg ∧ a.g28 = 0 ∧ a.excluded + a.ltcg = s.gain := by
  dsimp only [oldSplit, qsbsSplit, qsbsPct]
  cases separate <;> simp <;> split <;> simp <;> omega

structure GainLine where
  federalExcluded : Int
  federalLongTermAdded : Int
  californiaGainAdded : Nat
  result : Combined
  deriving ToJson

/-- The return excludes this sale on input. Other supplied items (e.g.
    externally determined credits) must be appropriate to the post-sale
    scenario. 540NR, loss netting and legacy 28%-rate gain are out of scope. -/
-- RTC 18152 17041
def sell (r : Case) (s : Sale) : Except String GainLine := do
  if !s.remainingConditionsVerified || !eligibleDates s.acquired s.sold then
    throw "QSBS conditions or dates outside the verified 2025 single-lot scenario"
  let h := r.household
  let c := r.california
  if c.residence.source?.isSome || h.shortTermGains < 0 || h.longTermGains < 0 ||
      c.adjustments.excluded1202Gain != 0 then
    throw "Requires resident with no capital losses or prior addback in this return"
  let a := oldSplit s (h.filing == .mfs)
  let us := {h with longTermGains := h.longTermGains + a.ltcg}
  let ca := {c with adjustments := {c.adjustments with excluded1202Gain := a.excluded.toNat}}
  let result ← calculate {r with household := us, california := ca}
  return ⟨a.excluded, a.ltcg, s.gain, result⟩

theorem anniversary :
    eligibleDates ⟨2020,9,8⟩ ⟨2025,9,8⟩ = false ∧
    eligibleDates ⟨2020,9,8⟩ ⟨2025,9,9⟩ = true := by decide +kernel

end California.Equity
