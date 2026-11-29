import TaxLaw.StateIncome
namespace TaxLaw.MoveLoss
open Lean
open TaxCode.Individual Taxable

-- The ordinary buckets are separately determined before the
-- residence test. A prior-year reinstatement is *not* a second
-- item of current-period income in the other column.
structure Period where
  resident : Bool
  fromCalifornia : Int
  fromElsewhere : Int
  historyIfAlwaysResident : Int
  historyIfAlwaysNonresident : Int
  deriving DecidableEq, ToJson, FromJson, Repr

def gross (p : Period) := p.fromCalifornia+p.fromElsewhere+p.historyIfAlwaysResident
def sourced (p : Period) :=
  if p.resident then gross p else p.fromCalifornia+p.historyIfAlwaysNonresident

def columns (p : List Period) (residentLoss nonresidentSourceLoss : Nat) : DualSource :=
  ⟨(p.map gross).sum, ((p.filter (·.resident)).map gross).sum,
    ((p.filter (!·.resident)).map Period.fromCalifornia).sum,
    ((p.filter (!·.resident)).map Period.historyIfAlwaysNonresident).sum,
    residentLoss,nonresidentSourceLoss⟩

theorem independently_restated (xs : List Period) (r n : Nat) :
    columnsCA (columns xs r n) = ((xs.map gross).sum,(xs.map sourced).sum,r+n) := by
  simp only [columns,columnsCA,Prod.mk.injEq,true_and,and_true]
  induction xs with
  | nil => rfl
  | cons a as ih =>
    cases h : a.resident <;> simp [h,sourced] at * <;> omega

theorem scope (p : Period) (f hist : Int) (a : p.resident = false) :
    sourced {p with fromElsewhere := f, historyIfAlwaysResident := hist} = sourced p := by
  simp [sourced,a]

theorem printed_rates (head : Bool) (year : Nat) :
    let ns := if head then [7300,17300,22300,27600,32600] else [3650,8650,13650,18950,23950]
    inCalifornia (.printedBase head year) = .baseAndMarginalsBeforeIndexAndConstitution ns
      (if 2009 ≤ year ∧ year < 2011 then [125,225,425,625,825,955] else [100,200,400,600,800,930])
      false := by
  by_cases short : 2009 ≤ year ∧ year < 2011
  · have : year = 2009 ∨ year = 2010 := by omega
    rcases this with rfl | rfl <;> simp [inCalifornia]
  · have a : year ≠ 2009 := by omega
    have b : year ≠ 2010 := by omega
    simp [inCalifornia,a,b,short]

theorem same_fiduciary_rate (n : Nat) :
    inCalifornia (.trustEstateCommonFund n) =
      .regularDollars (California.schedule (California.bands .single) n) := rfl

theorem effective_rate (f : Filing) (world here : Nat) :
    inCalifornia (.individual f world none) = .regularDollars (California.regularTax f world) ∧
    inCalifornia (.individual f world (some here)) =
      .regularDollars (California.portion here (if world = 0 then 0
        else California.nearest (10000 * California.regularTax f world) world)) := by
  cases world <;> simp [inCalifornia,caRateAmount,Int.mul_comm] <;> grind

theorem statutory_joint (allowed : Option Bool) (f : Filing) (t : Nat) :
    joint.rule.run (SourceReading.Subject.mk allowed (f,t)) =
      SourceReading.Decision.effect (marginal 2 (California.bands .single) t,
        California.regularTax f t) ↔
      allowed = some true ∧ (f = .mfj ∨ f = .qss) := by
  change (SourceReading.applyWhen _ (f == .mfj || f == .qss) _ = _) ↔ _
  rw [(SourceReading.requires_basis _ _ _).1]
  simp
end TaxLaw.MoveLoss
