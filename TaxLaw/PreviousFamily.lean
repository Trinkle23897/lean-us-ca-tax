import TaxLaw.RollAndReturn
import TaxLaw.PropertyChecks
namespace TaxLaw.RealLaw
open Lean
open Realty (Transfer)
-- The earlier CAML (Stats. 2021 ch. 427 §2) has an ordinary notice
-- window and a prospective branch, but no §63.2(f)(2) wildfire clock.
def noExtraWindow (t : Transfer) : Transfer :=
  {t with claim := t.claim.map (fun c => {c with wildfire := none})}
def earlierFamilies (t : Transfer) := familyEvent (noExtraWindow t)
theorem ordinary_window (t : Transfer) (v : AtEvent) :
    earlierFamilies t = some v ↔ t.date.valid2025 ∧ filed (noExtraWindow t) ∧
          v = result19 (noExtraWindow t) :=
  claim_and_valuation (noExtraWindow t) v
def ordinaryFile (t : Transfer) : Prop := ∀ c, t.claim = some c → c.wildfire = none
theorem old_and_new (t : Transfer) (h : ordinaryFile t) :
    earlierFamilies t = familyEvent t := by
  unfold earlierFamilies noExtraWindow
  congr 1
  have e : t.claim.map (fun c => {c with wildfire := none}) = t.claim := by
    cases g : t.claim with
    | none => rfl
    | some c =>
      simp only [Option.map_some,Option.some.injEq]
      rw [← h c g]
  rw [e]
def outOfTime (late : Bool) : Transfer := {Cases.gift with claim:=some (Cases.fireHome late)}
theorem wildfire_difference :
    (earlierFamilies (outOfTime false)).map (·.relief) = some (.prospective 2026) ∧
    (familyEvent (outOfTime false)).map (·.relief) = some .retroactive ∧
    (earlierFamilies (outOfTime true)).map (·.relief) = some .unavailable ∧
    (familyEvent (outOfTime true)).map (·.relief) = some .unavailable :=
  by decide +kernel
end TaxLaw.RealLaw
