import TaxLaw.PrintedEffect
namespace TaxLaw.Quoted
open Lean
open California (Date)

structure Query where
  piece : Piece
  context : Option Bool
  facts : Facts
  deriving Repr, FromJson, ToJson

structure Answer where
  reading : Result
  deriving Repr, ToJson, DecidableEq

def evaluate (q : Query) := Answer.mk (interpret q.piece q.context q.facts)

def exclusion (meets : Option Bool) : Query :=
  ⟨.definition ⟨"eligible individual",.doesNotInclude,
      "any individual who claims the benefits of section 911 (relating to citizens or residents living abroad) for the taxable year"⟩,
   some true,.definition "eligible individual" meets⟩

def county (cityAndCounty context : Bool) : Query :=
  ⟨.definition ⟨"County",.shallInclude,"a city and county"⟩,some context,
    .definition "County" (some cityAndCounty)⟩

def pteWindow (newer : Bool) : Window :=
  let y := if newer then 2026 else 2021
  ⟨.taxable,true,.beginning,⟨.since,⟨y,1,1⟩⟩,some ⟨true,none,⟨.before,⟨y+5,1,1⟩⟩⟩⟩

def pteEnd (newer : Bool) (y : Nat) : Query :=
  ⟨.period (pteWindow newer),some true,.period (calendarDates .taxable y)⟩

def pteWeek (newer : Bool) : Query :=
  ⟨.period (pteWindow newer),some true,.period (.elected true ⟨12,5,false,2026,true⟩)⟩

theorem changeover :
    (evaluate (pteEnd false 2025)).reading = .resolved (.condition true) ∧
    (evaluate (pteEnd false 2026)).reading = .resolved (.condition false) ∧
    (evaluate (pteEnd true 2026)).reading = .resolved (.condition true) ∧
    (evaluate (pteWeek false)).reading = .resolved (.condition false) ∧
    (evaluate (pteWeek true)).reading = .resolved (.condition true) := by decide +kernel

def excess (v : Int) : Query :=
  ⟨.threshold ⟨true,"in excess of",1000000⟩,some true,.threshold (some 1000000) v⟩

def afterDemand (context : Option Bool) : Query :=
  ⟨.nominal false 25,context,.nominal ⟨2025,12,8⟩⟩

theorem only_one_ground :
    (evaluate (exclusion (some true))).reading = .resolved (.member false) ∧
    (evaluate (exclusion (some false))).reading = .review ∧
    (evaluate (county false true)).reading = .review ∧
    (evaluate (afterDemand none)).reading = .review ∧
    (evaluate (afterDemand (some true))).reading = .resolved (.nominalDay ⟨2026,1,2⟩) := by
  decide +kernel
end TaxLaw.Quoted
