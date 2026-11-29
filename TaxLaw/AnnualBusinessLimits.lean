import TaxLaw.PerformanceAndPayment
namespace TaxLaw.CarryLaw
open Lean
-- §461(l)(1). Incorporate the two sequenced amendments
-- applicable after 2026, P.L. 117-169 and P.L. 119-21.
-- RTC §17560.5 uses a different first year. Applied after §469
-- or §17561. An S or partnership claim belongs with the owner.
def inBusinessYear (ca : Bool) (x : Nat × Bool) :=
 !x.2 && (if ca then x.1≥2019 else x.1≥2021)
theorem never_on_corporation (ca : Bool) (x : Nat × Bool) (v : Bool) :
 some (inBusinessYear ca x)=some v ↔
 (v ↔ ¬x.2 ∧ ((ca ∧ 2019≤x.1) ∨ (¬ca ∧ 2021≤x.1))) := by
 cases ca <;>simp [inBusinessYear] <;>grind
def published (ca : Bool) (x : Nat × Bool) :=
 if x.1=2025 then some (Loss.threshold x.2)
 else if !ca && x.1==2026 then some (if x.2 then 512000 else 256000) else none
theorem indexed_cutoff (ca : Bool) (x : Nat × Bool) (n : Nat) :
 published ca x=some n ↔
 (x.1=2025 ∧ n=313000*(if x.2 then 2 else 1)) ∨
 (x.1=2026 ∧ ¬ca ∧ n=256000*(if x.2 then 2 else 1)) := by
 simp [published,Loss.threshold]; grind
-- Cost-of-living increase ratio a/b under §1(f)(3), using
-- 2024 as base for years after 2025. Round before doubling.
structure Ratio461 where
 forYear : Nat
 baseYear : Nat
 adjustment : Nat
 scale : Nat
 joint : Bool
 deriving ToJson,FromJson,Repr
def adjusted461 (x : Ratio461) :=
 if x.forYear<2026 || x.baseYear != 2024 || x.scale==0 then none else
 let thousands:=(500*(x.scale+x.adjustment)+x.scale)/(2*x.scale)
 some (thousands*(if x.joint then 2000 else 1000))
theorem rebased (x : Ratio461) (v : Nat) :
 adjusted461 x=some v ↔
 x.forYear≥2026 ∧ x.baseYear=2024 ∧ x.scale>0 ∧
 v=((500*(x.scale+x.adjustment)+x.scale)/(2*x.scale))*(if x.joint then 2000 else 1000) := by
 simp [adjusted461];grind
structure Allocated where
 usOwnerEnd : Nat
 ownerFirstDay : Nat
 calendarOrFiscalEntityEnd : Nat
 partnership : Bool
 sCorporation : Bool
 distributiveShare : Int
 proRataShare : Int
 deriving ToJson,FromJson,Repr
def distributive (x : Allocated) :=
 if x.partnership==x.sCorporation || x.ownerFirstDay>x.usOwnerEnd then none else
 if x.calendarOrFiscalEntityEnd<x.ownerFirstDay || x.calendarOrFiscalEntityEnd>x.usOwnerEnd
 then some 0 else some (if x.partnership then x.distributiveShare else x.proRataShare)
theorem within_owner_year (x : Allocated) (k : Int) :
 distributive x=some k ↔
 x.partnership≠x.sCorporation ∧ x.ownerFirstDay≤x.usOwnerEnd ∧
 ((x.ownerFirstDay≤x.calendarOrFiscalEntityEnd ∧ x.calendarOrFiscalEntityEnd≤x.usOwnerEnd ∧
   ((x.partnership ∧ k=x.distributiveShare) ∨ (x.sCorporation ∧ k=x.proRataShare))) ∨
  ((x.calendarOrFiscalEntityEnd<x.ownerFirstDay ∨ x.usOwnerEnd<x.calendarOrFiscalEntityEnd) ∧ k=0)) := by
 unfold distributive;grind
-- Whether the 2025 loss-based Form 461 filing test is met.
-- CA prior-year claims and other reporting duties apply separately.
def mustReport (ca : Bool) (x : Bool × Int × List Int) :=
 -x.2.1>Loss.threshold x.1 || (!ca && x.2.2.any (· < -156500))
theorem file_even_if_offset (ca : Bool) (x : Bool × Int × List Int) (v : Bool) :
 some (mustReport ca x)=some v ↔
 (v ↔ -x.2.1>Loss.threshold x.1 ∨ (¬ca ∧ ∃ a ∈ x.2.2, a < -156500)) := by
 have h : mustReport ca x=true ↔ -x.2.1>Loss.threshold x.1 ∨ (¬ca ∧ ∃ a ∈ x.2.2, a < -156500):=by
  simp [mustReport,List.any_eq_true]
 rw [←h]; simp;grind
end TaxLaw.CarryLaw
