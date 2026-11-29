import TaxLaw.DuesAdjustment
namespace TaxLaw.Conditional
open Lean
open Quoted
set_option maxRecDepth 20000

theorem end_discharge (r : Receipt) (state leave dies : Bool) :
    interpret (.implication liabilityEndUS) (some true) (given r.exceptionalEndInYear) =
      implied r.exceptionalEndInYear ∧
    (r.exceptionalEndInYear → includeNow state r leave dies = unreported r) :=
  ⟨consequences liabilityEndUS (by decide) _,by intro f; simp [includeNow,f]⟩

theorem end_state (r : Receipt) (leave dies : Bool) :
    interpret (.implication liabilityEndCA) (some true) (given r.exceptionalEndInYear) =
      implied r.exceptionalEndInYear ∧
    interpret (.implication taxpayerCeasesState) (some true) (given leave) = implied leave ∧
    (r.exceptionalEndInYear ∨ leave → includeNow true r leave dies = unreported r) := by
  refine ⟨consequences liabilityEndCA (by decide) _,consequences taxpayerCeasesState (by decide) _,?_⟩
  simp [includeNow]; grind

theorem cessation (r : Receipt) (leave dies : Bool) :
    interpret (.implication taxpayerCeasesUS) (some true) (given dies) = implied dies ∧
    (dies → includeNow false r leave dies = unreported r) ∧
    (!dies → !r.exceptionalEndInYear → includeNow false r true dies = current r) := by
  refine ⟨consequences taxpayerCeasesUS (by decide) _,?_⟩
  simp [includeNow]; grind

theorem end_membership (r : Receipt) (dies : Bool) :
    interpret (.implication liabilityEndDues) (some true) (given r.exceptionalEndInYear) =
      implied r.exceptionalEndInYear ∧
    interpret (.implication taxpayerCeasesDues) (some true) (given dies) = implied dies ∧
    (dies ∨ r.exceptionalEndInYear → includeNow false r false dies = unreported r) := by
  refine ⟨consequences liabilityEndDues (by decide) _,consequences taxpayerCeasesDues (by decide) _,?_⟩
  simp [includeNow]; grind

-- Companion lines assume a confirmed receipt-year default. Prior
-- consistency, method changes, refunds and successor §381 cases
-- require their own computation and are excluded in the joint entry.
def recognizes (ca : Bool) (e : Election) (r : Receipt) (leave dies : Bool) :=
  match how ca false e r 2025 with
  | .spreadOrAccelerate => includeNow ca r leave dies
  | .electiveShort | .ordinary => if r.receipt.year == 2025 then r.gross else 0
  | .earlierConsistentMethod => 0 -- joint entry rejects

theorem state_exits_only (r : Receipt) (i j : Election) (h : how false false i r 2025 = .spreadOrAccelerate)
    (g : how true false j r 2025 = .spreadOrAccelerate) (continues : !r.exceptionalEndInYear) :
    recognizes true j r true false = unreported r ∧
    recognizes false i r true false = current r ∧
    recognizes false i r true false ≤ recognizes true j r true false := by
  have eq := (conserved r false true false).1
  simp [recognizes,h,g,includeNow] at *
  simp only [unreported] at *
  grind
end TaxLaw.Conditional
