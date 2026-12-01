import TaxLaw.CheckCorporateSalesDates

namespace TaxLaw.CheckCorporate
open Lean StatutoryCheck
open California (Date)

/-- The catalogue may contain only the later text. Return the version number of the enactment in force on the day of the transaction. -/
structure Enactment (E : Type) where
  operativeKey : String
  requestedVersionOperative : Bool
  effectUnderOperativeVersion : E
  deriving Repr, ToJson, DecidableEq

def underText {E : Type} (operative requested : String) (day : Date) (v : E) : Outcome (Enactment E) :=
  requireFacts (salesYear day) salesYearGap
    (assess true (operative != requested) ⟨operative,operative == requested,v⟩)

def VersionOf {E : Type} (text : String → Prop) (requested : String) (day : Date)
    (terms : E → Prop) (y : Outcome (Enactment E)) :=
  Supported (salesYear day) salesYearGap
    (Determination True (¬text requested)
      (fun v => text v.operativeKey ∧ (v.requestedVersionOperative ↔ text requested) ∧
        terms v.effectUnderOperativeVersion) y) y

theorem edition {E : Type} {text : String → Prop} {v : E} {terms : E → Prop}
    {d : Date} {active requested : String}
    (identity : ∀ key, active = key ↔ text key) (effect : ∀ w, v = w ↔ terms w) (y : Outcome (Enactment E)) :
    underText active requested d v = y ↔ VersionOf text requested d terms y := by
  apply supported Iff.rfl
  apply determines (by simp) (by simp [←identity])
  rintro ⟨key,on,w⟩
  simp [←identity,←effect]
  grind

end TaxLaw.CheckCorporate
