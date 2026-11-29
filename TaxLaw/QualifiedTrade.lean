import TaxLaw.Options
import TaxCode.Individual.B.Deductions

namespace TaxLaw.QBI
open Lean TaxCode.Individual

/-- IRC §199A(c)(3),(4), §1.199A-3. Items are signed shares that
    are *allowed* after basis, at-risk, passive and excess loss rules.
    Services as an employee and C corporation income never qualify. -/
inductive Item where
  | ordinary | capital | dividend | patron1385 | relatedInterest | otherInterest
  | excluded954CD | notional | hedge1221 | businessAnnuity | otherAnnuity
  | attachedToExclusion | reasonablePay | guaranteedServices | regulated707aServices
  | ordinaryNOL | eblNowDeductible | previousLoss (year : Nat)
  /-- Only the part on which §224(a) is allowable. §199A(c)(4)(D). -/
  | deductibleTip224
  deriving Repr, ToJson, FromJson, DecidableEq

def includible : Item → Bool
  | .ordinary | .patron1385 | .relatedInterest | .hedge1221 | .businessAnnuity
  | .eblNowDeductible => true
  | .previousLoss year => 2018 ≤ year && year < 2025
  | _ => false

structure Amount where
  kind : Item
  /-- §864(c) applied with §199A substitutions and Puerto Rico rule. -/
  connected : Bool
  takenIntoTaxableIncome : Bool
  value : Int
  deriving Repr, ToJson, FromJson

def includeAmount (x : Amount) : Int :=
  if x.connected && x.takenIntoTaxableIncome && includible x.kind then x.value else 0

def outside (employee cCorp eligible162RentalOrRelatedLease : Bool) :=
  employee || cCorp || !eligible162RentalOrRelatedLease

theorem ordinary_vs_excess_loss (a : Int) :
    includeAmount ⟨.ordinaryNOL,true,true,a⟩ = 0 ∧
      includeAmount ⟨.eblNowDeductible,true,true,a⟩ = a ∧
      includeAmount ⟨.eblNowDeductible,true,false,a⟩ = 0 := by simp [includeAmount,includible]

inductive Field where
  | health | law | accounting | actuarial | performingArts | consulting | athletics
  | financial | brokerage | endorsementOrAppearance | investment | tradeOrDeal
  | engineering | architecture | other
  deriving Repr, ToJson, FromJson, DecidableEq

def specified : Field → Bool
  | .engineering | .architecture | .other => false
  | _ => true

def incidental (all attributable : Nat) :=
  if all ≤ 25000000 then decide (10*attributable < all) else decide (20*attributable < all)

def sstb (f : Field) (all attributable : Nat) (portionToCommonlyOwnedSSTB : Bool) :=
  portionToCommonlyOwnedSSTB || (specified f && !incidental all attributable)

theorem strict_service_boundary (n : Nat) :
    (10*n ≤ 25000000 → sstb .health (10*n) n false = true) ∧
    (20*n > 25000000 → sstb .consulting (20*n) n false = true) ∧
    sstb .architecture (10*n) n false = false := by simp [sstb,specified,incidental]; grind

def presumedEmployee (formerSubstantiallySameForThemOrRelated rebutted : Bool)
    (stopped now : California.Date) :=
  formerSubstantiallySameForThemOrRelated && !rebutted && stopped.stamp ≤ now.stamp &&
    now.stamp < (ISO.afterMonths stopped 36).stamp

def wages (under6051andAllocable : Bool) (daysLateWithExtensions amount : Nat) :=
  if under6051andAllocable && daysLateWithExtensions ≤ 60 then amount else 0

structure Asset where
  unadjustedBasis : Nat
  tangibleDepreciable : Bool
  availableHeldAtClose : Bool
  businessUseThisYear : Bool
  placed : California.Date
  lastFull168YearExcludingADS : Nat
  boughtWithin60AndDisposedWithin120OfAcquisition : Bool
  daysUsed : Nat
  demonstratedOtherPrincipalPurpose : Bool
  deriving Repr, ToJson, FromJson

def liveAtClose (p : Asset) :=
  p.placed.valid && p.placed.year ≤ 2025 &&
    (20251231 ≤ (ISO.afterMonths p.placed 120).stamp || 2025 ≤ p.lastFull168YearExcludingADS)

def rapid (p : Asset) :=
  p.boughtWithin60AndDisposedWithin120OfAcquisition && p.daysUsed < 45 &&
    !p.demonstratedOtherPrincipalPurpose

def capital (p : Asset) :=
  if p.tangibleDepreciable && p.availableHeldAtClose && p.businessUseThisYear &&
    liveAtClose p && !rapid p then p.unadjustedBasis else 0

theorem limits_on_bases (p : Asset) (days w : Nat) (paid : Bool) :
    (rapid p = true ∨ liveAtClose p = false → capital p = 0) ∧
    (60 < days → wages paid days w = 0) ∧ wages true 60 w = w := by
  simp [capital,wages]; grind

structure REIT where
  dividendOrRICReported : Nat
  eligibleDaysIn91AroundEx : Nat
  requiredToPayRelatedAmount : Bool
  isCapitalOrQualifiedDividend : Bool
  deriving Repr, ToJson, FromJson

def countREIT (p : REIT) :=
  if p.eligibleDaysIn91AroundEx > 45 && !p.requiredToPayRelatedAmount &&
    !p.isCapitalOrQualifiedDividend then p.dividendOrRICReported else 0

theorem reit_days (v : Nat) :
    countREIT ⟨v,45,false,false⟩ = 0 ∧ countREIT ⟨v,46,false,false⟩ = v ∧
    countREIT ⟨v,46,true,false⟩ = 0 ∧ countREIT ⟨v,46,false,true⟩ = 0 := by simp [countREIT]

/-- Grouping under Treas. Reg. §1.199A-4. The common owner or
    group must hold the required amount in *each* business. -/
structure Together where
  minimumCommonOwnershipBps : Nat
  majorityIncludingLastDay : Bool
  consistentYearEnds : Bool
  sameOrCustomaryProducts : Bool
  sharedFunctionsOrFacilities : Bool
  coordinatedOrReliant : Bool
  disclosureAndConsistencyConfirmed : Bool
  deriving Repr, ToJson, FromJson

def common (p : Together) :=
  (p.sameOrCustomaryProducts && p.sharedFunctionsOrFacilities) ||
    (p.coordinatedOrReliant && (p.sameOrCustomaryProducts || p.sharedFunctionsOrFacilities))

def combine (p : Together) (someSSTB : Bool) :=
  5000 ≤ p.minimumCommonOwnershipBps && p.minimumCommonOwnershipBps ≤ 10000 &&
    p.majorityIncludingLastDay && p.consistentYearEnds &&
    common p && p.disclosureAndConsistencyConfirmed && !someSSTB

theorem cannot_group_service (p : Together) :
    combine p true = false ∧ (p.minimumCommonOwnershipBps < 5000 → combine p false = false) := by
  simp [combine]; grind

end TaxLaw.QBI
