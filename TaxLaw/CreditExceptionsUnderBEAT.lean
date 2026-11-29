import TaxLaw.CorporateStatementsInThreeTests
import TaxLaw.ErosionItems
namespace TaxLaw.MinimumLaw
open Lean
open Alt (ErosionCase ErosionResult eroding rate59A)

/-- Tax years beginning in the indicated calendar years. The change
    made by PL 119-21 §70331 starts after 2025. -/
def beatRate (earlier : Bool) (p : Nat × Bool) :=
  if p.1 < 2018 || p.1 > (if earlier then 2025 else 2026) then none
  else some (rate59A p.1 p.2)

theorem rate_by_start_year (earlier : Bool) (p : Nat × Bool) (v : Nat) :
    beatRate earlier p = some v ↔
      2018 ≤ p.1 ∧ p.1 ≤ 2026 ∧ (earlier → p.1 ≤ 2025) ∧
      v = (if p.1=2018 then 500 else if p.1=2026 then 1050 else 1000) +
          (if p.2 then 100 else 0) := by
  cases earlier <;> simp [beatRate, rate59A] <;> grind

/-- The gross credits include any amounts allowed under §§33, 37
    and 53. 26 CFR 1.59A-5(b)(3)(i)(C) protects those three. -/
structure Allowances where
  beforeRemovingProtectedCredits : ErosionCase
  section33 : Nat
  section37 : Nat
  section53 : Nat
  deriving Repr, ToJson, FromJson

def protectedCredits (x : Allowances) := x.section33+x.section37+x.section53
def omitCredits (x : Allowances) :=
  let c := x.beforeRemovingProtectedCredits
  {c with allowedChapterCredits := c.allowedChapterCredits - protectedCredits x}
def beat2025 (x : Allowances) : Option ErosionResult :=
  let c := omitCredits x
  if protectedCredits x ≤ x.beforeRemovingProtectedCredits.allowedChapterCredits && Alt.erosionCase c
  then some (eroding c) else none

theorem regular_tax_for_BEAT (x : Allowances) (v : ErosionResult) :
    let c := omitCredits x
    beat2025 x = some v ↔ Alt.erosionCase c ∧
      c.allowedChapterCredits+protectedCredits x = x.beforeRemovingProtectedCredits.allowedChapterCredits ∧
      v = eroding c ∧
      v.tax+v.protected42_45_48 = v.without42_45_48 ∧ (v.subject = false → v.tax=0) := by
  have eq := Alt.protected_only_once (omitCredits x)
  have bound : (omitCredits x).allowedChapterCredits + protectedCredits x =
      x.beforeRemovingProtectedCredits.allowedChapterCredits ↔
      protectedCredits x ≤ x.beforeRemovingProtectedCredits.allowedChapterCredits := by
    simp only [omitCredits]
    omega
  simp only [beat2025,bound]
  grind

def withPriorCredit (u : ErosionCase) (n : Nat) : Allowances :=
  ⟨{u with allowedChapterCredits := u.allowedChapterCredits+n},0,0,n⟩

theorem no_circular_credit (u : ErosionCase) (amount : Nat) :
    beat2025 (withPriorCredit u amount) = beat2025 (withPriorCredit u 0) := by
  simp [beat2025,withPriorCredit,protectedCredits,omitCredits]

def protectedBill (w : Nat) (bank : Bool) := withPriorCredit (Alt.bill w bank) 140000
end TaxLaw.MinimumLaw
