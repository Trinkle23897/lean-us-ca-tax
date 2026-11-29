import TaxLaw.StateCompanyComparison
namespace TaxLaw.MinimumLaw
open Lean
open Alt (Basis StatementInput Books Credited ForeignCredit income)
deriving instance ToJson, FromJson for Basis

def statedAFSI (z : Basis × StatementInput) : Option Books :=
  if Alt.mayUse z.2 then some (income z.1 z.2) else none

/-- Keep the negative CFC aggregate in its own account. Compute
    the 80% loss cap after including the nonnegative CFC amount. -/
def AdjustedStatement (b : Basis) (x : StatementInput) (v : Books) :=
  let aggregate := if b = .worldwide then 0 else x.proRataCFCIncome.sum-x.priorNegativeCFC
  Alt.mayUse x ∧ v.deltas = x.items.map (Alt.delta 2025 b x.electFTC) ∧
  ((v.cfcNow:Int)-v.cfcNext = aggregate ∧ (v.cfcNow=0 ∨ v.cfcNext=0)) ∧
  v.beforeLoss = x.net+v.deltas.sum+v.cfcNow ∧ v.afterLoss+v.usedLoss = v.beforeLoss ∧
  (if b = .liability then v.usedLoss = min (Alt.fsloss x.fsLosses) (Corp.eighty v.beforeLoss.toNat) ∧
                           v.nextLoss + v.usedLoss = Alt.fsloss x.fsLosses + (-v.beforeLoss).toNat
   else v.nextLoss=0 ∧ v.usedLoss=0)

theorem book_basis_for_each_purpose (z : Basis × StatementInput) (v : Books) :
    statedAFSI z = some v ↔ AdjustedStatement z.1 z.2 v := by
  obtain ⟨b,x⟩ := z
  have amounts (raw : Int) (n c : Nat) :
      (n:Int)-c=raw ∧ (n=0 ∨ c=0) ↔ n=raw.toNat ∧ c=(-raw).toNat := by omega
  simp only [AdjustedStatement, amounts]
  clear amounts
  cases v
  cases b <;> simp [statedAFSI,income,Alt.cfc] <;> grind (splits := 16)

def sufficientHistory (g : Corp.Group) :=
  g.start ≥ 2020 && g.start + g.history.length == 2025 &&
  g.history.all (fun h => 1 ≤ h.months && h.months ≤ 12) &&
  g.releasedFrom.all (fun y => 2023 ≤ y && y ≤ 2025)

def subjectOrExcluded (p : Corp.Group × Bool) : Option Bool :=
  if sufficientHistory p.1 then some (Alt.eligible59 p.1 p.2) else none

theorem previous_qualifying_year (p : Corp.Group × Bool) (v : Bool) :
    subjectOrExcluded p = some v ↔ sufficientHistory p.1 ∧
      (v = true ↔ p.2 = false ∧ ∃ y, 2022 ≤ y ∧ y ≤ 2024 ∧ Corp.historical p.1 y) := by
  have years : (∃ y, 2022 ≤ y ∧ y ≤ 2024 ∧ Corp.historical p.1 y) ↔ Corp.applicable p.1 := by
    simp only [Corp.applicable,List.any_eq_true]
    have mem (y : Nat) : y ∈ [2022,2023,2024] ↔ 2022 ≤ y ∧ y ≤ 2024 := by simp; omega
    simp only [mem,and_assoc]
  rw [years]
  simp only [subjectOrExcluded,Alt.eligible59]
  cases v <;> simp <;> grind

abbrev AMTForeign := Bool × Nat × ForeignCredit
def current59 (p : AMTForeign) : Option Credited :=
  let c := p.2.2
  if c.old.length=5 ∧ (c.old.take 3).sum=0
  then some (Alt.credit59 p.1 p.2.1 c) else none

theorem current_then_old (p : AMTForeign) (v : Credited) :
    let f := p.2.2
    current59 p = some v ↔
    f.old.length=5 ∧ (f.old.take 3).sum=0 ∧ v = Alt.credit59 p.1 p.2.1 f ∧
    v.total ≤ v.directTaxes + v.ceiling ∧ v.current + v.previous + v.expires + v.next.sum =
      (if p.1 then f.shareOfEligibleCFCTax else 0) + f.old.sum := by
  have a := Alt.foreign_ceiling p.1 p.2.1 p.2.2
  have b := Alt.credit_balances p.1 p.2.1 p.2.2
  simp only [current59]
  grind

def deficit (b : Basis) : Basis × StatementInput := (b, (Alt.pages 45000000 5000000).statement)
def after2023 (elect : Bool) : AMTForeign := (elect,9000000,(Alt.pages 59000000 0).foreignTax)
def billion (foreign : Bool) (x : Nat) : Corp.Group × Bool :=
  (⟨2020,List.replicate 5 ⟨12,x,1000000001,600000000⟩,foreign,none⟩,false)
end TaxLaw.MinimumLaw
