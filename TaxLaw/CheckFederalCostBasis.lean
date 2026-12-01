import TaxLaw.StatutoryCheck
import TaxLaw.CheckFederalStockBasis
import TaxLaw.CheckFederalAssetCost

namespace TaxLaw.CheckFederalCostBasis
open Lean StatutoryCheck

open California (Date)
open CheckFederalSale (Basis)
open CheckFederalSecurityAccounts (Average)

-- Use the basis of the affected shares before and after averaging.
-- This determination applies to all identical shares in the account.
structure Change where
  priorMethod : Average
  started : Date
  voluntaryWrittenNotice : Option Date
  firstDisposition : Option Date
  custodianExtendedThrough : Option Date
  seeksRevocation : Bool
  withdrewFromOrTerminatedPlan : Bool
  beforeAveraging : Basis
  basisImmediatelyBeforeChange : Basis
  deriving Repr, ToJson, FromJson

def revoked (q : Change) :=
  q.priorMethod == .taxpayerWrittenSelection && q.seeksRevocation && q.voluntaryWrittenNotice.any
    (fun d => d.stamp ≤ max (q.started.stamp+10000) ((q.custodianExtendedThrough.map Date.stamp).getD 0) &&
      q.firstDisposition.all (fun t => d.stamp ≤ t.stamp))

def timely (q : Change) : Prop :=
  q.seeksRevocation ∧ q.priorMethod = .taxpayerWrittenSelection ∧
    ∃ d ∈ q.voluntaryWrittenNotice,
      (d.stamp ≤ q.started.stamp+10000 ∨ ∃ e ∈ q.custodianExtendedThrough, d.stamp ≤ e.stamp) ∧
      ∀ t ∈ q.firstDisposition, d.stamp ≤ t.stamp

theorem timely_revocation (q : Change) : revoked q = true ↔ timely q := by
  cases v : q.voluntaryWrittenNotice <;> cases s : q.firstDisposition <;>
    cases c : q.custodianExtendedThrough <;> simp [revoked,timely,v,s,c] <;> grind

inductive Facts where
  | cost (q : CheckFederalAssetCost.Facts)
  | identify (q : CheckFederalStockBasis.Disposal)
  | leaveAverage (q : Change)
  deriving Repr, ToJson, FromJson

inductive Result where
  | initial (basis : CheckFederalAssetCost.Report)
  | portions (lots : CheckFederalStockBasis.Calculation)
  | originalRestoredSingleAccountVoid (basis : Basis)
  | prospectiveOnly (basis : Basis)
  deriving Repr, DecidableEq, ToJson

def changes (q : Change) :=
  q.priorMethod != .noAverage && (q.voluntaryWrittenNotice.isSome || q.withdrewFromOrTerminatedPlan)

def supported (q : Change) :=
  q.started.valid && q.started.year ≤ 2025 &&
    q.voluntaryWrittenNotice.all (fun d => d.valid && d.year == 2025 && q.started.stamp ≤ d.stamp) &&
    q.firstDisposition.all (fun d => d.valid && q.started.stamp ≤ d.stamp) &&
    q.custodianExtendedThrough.all Date.valid

def dates := "核对既有基础方法、书面通知、首次处置与延期日期"

def attach {E : Type} (wrap : E → Result) : Outcome E → Outcome Result
  | .outside => .outside
  | .needs q => .needs q
  | .ordinary v => .ordinary (wrap v)
  | .special v => .special (wrap v)

def run : Facts → Outcome Result
  | .cost q => attach .initial (CheckFederalAssetCost.run q)
  | .identify q => attach .portions (CheckFederalStockBasis.run q)
  | .leaveAverage q =>
    if !changes q then .outside else if !supported q then .needs dates
    else if revoked q then .special (.originalRestoredSingleAccountVoid q.beforeAveraging)
    else .ordinary (.prospectiveOnly q.basisImmediatelyBeforeChange)

def law : Facts → Outcome Result → Prop
  | .cost c,y => ∃ d, CheckFederalAssetCost.law c d ∧ y = attach .initial d
  | .identify s,y => ∃ d, CheckFederalStockBasis.law s d ∧ y = attach .portions d
  | .leaveAverage q,y => (changes q = false ∧ y = .outside) ∨
      (changes q ∧ supported q = false ∧ y = .needs dates) ∨
      (changes q ∧ supported q ∧
        ((timely q ∧ y = .special (.originalRestoredSingleAccountVoid q.beforeAveraging)) ∨
         (¬timely q ∧ y = .ordinary (.prospectiveOnly q.basisImmediatelyBeforeChange))))

theorem agrees (x : Facts) (y : Outcome Result) : run x = y ↔ law x y := by
  cases x <;> simp only [run,law,← CheckFederalStockBasis.agrees,← CheckFederalAssetCost.agrees,
      ← timely_revocation,exists_eq_left'] <;> grind

def exampleChange : Change :=
  ⟨.taxpayerWrittenSelection,⟨2024,12,1⟩,some ⟨2025,12,1⟩,none,none,true,false,
    ⟨12000,12000⟩,⟨14000,14000⟩⟩

theorem prior_sale_or_broker_default :
    run (.leaveAverage exampleChange) = .special (.originalRestoredSingleAccountVoid ⟨12000,12000⟩) ∧
    run (.leaveAverage {exampleChange with firstDisposition := some ⟨2025,11,30⟩}) =
      .ordinary (.prospectiveOnly ⟨14000,14000⟩) ∧
    run (.leaveAverage {exampleChange with priorMethod := .brokerDefault}) =
      .ordinary (.prospectiveOnly ⟨14000,14000⟩) := by decide +kernel

def basis : Rule := rule law run agrees (.identify CheckFederalStockBasis.sample)

end TaxLaw.CheckFederalCostBasis
