import TaxLaw.CrossReferenceList
import TaxLaw.CreditRefund
namespace TaxLaw.ConstructionLaw
open Lean
open Conform (Era era)
open California (Date)

inductive CapVersion where
 | half | recovery | chapter42 | chapter344 | after2029
 deriving DecidableEq,Repr,ToJson,FromJson
def governs (k : CapVersion) (start : Nat) : Bool :=
 match k with
 | .half => era start == .oldHalf
 | .recovery => era start == .early
 | .chapter42 => era start == .fiveMillion && start < 2027
 | .chapter344 => era start == .fiveMillion && start ≥ 2027
 | .after2029 => era start == .percentage

/-- Evidence for the tax year being tested. A favorable finding concerns
    the multiyear General Fund forecast without either suspension. -/
inductive Budget where
 | noWaiverInAnnualBudget
 | enactedButNoFavorableFinding
 | enactedAndFoundSufficient (day : Date)
 | unresolved
 deriving Repr,ToJson,FromJson
def waiver (start : Nat) : Budget → Option Bool
 | .unresolved => none
 | .enactedAndFoundSufficient d =>
    if d.valid then some (decide (d.stamp ≤ 10000*start+514)) else none
 | _ => some false

theorem waiver_requires_both (year : Nat) (f : Budget) :
  waiver year f = some true ↔ ∃ d, f = .enactedAndFoundSufficient d ∧
    d.valid ∧ d.stamp ≤ 10000*year+514 := by
  cases f <;> simp [waiver]

structure CapTest where
 start : Nat
 oldIncome : Int
 forecast : Budget
 deriving Repr,ToJson,FromJson
def trigger (f : CapTest) := f.start == 2025 || f.start == 2026
def inForce (k : CapVersion) (f : CapTest) : Option Bool :=
 if !governs k f.start then none
 else if k == .half then some (decide (500000 ≤ f.oldIncome))
 else if trigger f then (waiver f.start f.forecast).map (!·)
 else some true
theorem test_era (k : CapVersion) (f : CapTest) (v : Bool) :
   inForce k f = some v ↔ governs k f.start ∧
   ((k = .half ∧ (v=true ↔ 500000≤f.oldIncome)) ∨
    (k ≠ .half ∧ trigger f ∧ waiver f.start f.forecast = some (!v)) ∨
    (k ≠ .half ∧ ¬trigger f ∧ v = true)) := by
  unfold inForce
  split
  · simp_all
  · split
    · cases v <;> simp_all
    · cases w:waiver f.start f.forecast <;> cases v <;> simp_all <;> grind

theorem older_text_required (k : CapVersion) (f : CapTest) (year : f.start = 2025) :
   inForce k f = some true ↔ k = .chapter42 ∧ waiver 2025 f.forecast = some false := by
  cases k <;> simp [test_era,trigger,year,governs,era]
def netBusiness08 (direct netIndirectPartnershipOrS rental farming : Int) :=
   direct+netIndirectPartnershipOrS+rental+farming
def olderPIT (x : Int × Int × Int × Int) :=
   decide (netBusiness08 x.1 x.2.1 x.2.2.1 x.2.2.2 ≥ 500000)
theorem include_rent (x : Int × Int × Int × Int) (v : Bool) :
   some (olderPIT x) = some v ↔ (v=true ↔
     500000-x.2.2.1-x.2.2.2 ≤ x.1+x.2.1) := by
   cases v <;> simp [olderPIT,netBusiness08] <;> omega
end TaxLaw.ConstructionLaw
