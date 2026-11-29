import TaxLaw.CompanyTaxOnOrdinary
namespace TaxLaw.SubSLaw
open Lean
-- The earlier RTC §23809(c) contained no date pair. The state
-- version question has no opinion on the continued existence of
-- a federal provision to which that sentence once referred.
def excludedCoordination (older : Bool) (p : Nat × Nat) :=
 let now:=oldYears p
 (older || now.1,now.2)
theorem dated_language (older : Bool) (p : Nat × Nat) (v : Bool × Bool) :
 some (excludedCoordination older p)=some v ↔
 (v.1=true ↔ older ∨ (p.1<20180101 ∧ p.2<20250101)) ∧
 (v.2=true ↔ 20020101≤p.1) := by
 have m:=(historic_coordination p _).mp rfl
 rcases v with ⟨a,b⟩
 simp [excludedCoordination];grind
end TaxLaw.SubSLaw
