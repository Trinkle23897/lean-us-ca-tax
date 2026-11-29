import TaxLaw.CounterFacts
namespace TaxLaw.Dine
open Lean
inductive Election where
  | noElection | separatelyAccountedFullRecords | electedFailedRecords
  deriving ToJson, FromJson, Repr, DecidableEq

structure Sale where
  item : Product
  humanConsumption : Bool
  toGo : Bool
  servedAsMeal : Bool
  facility : Facility
  door : Gate
  parking : Parking
  serving : Serving
  style : Retail.FoodKind
  temperature : Temperature
  vending : Bool
  election : Election
  recordsOfUnsuitableToGo : Bool
  deriving ToJson, FromJson, Repr

def separate (x : Sale) :=
  x.toGo && x.election == .separatelyAccountedFullRecords

-- Subdivision (f) overrides only paragraph (d)(6).
def sixth (x : Sale) (ratios : Option Bool) :=
  if suitable x.serving && !separate x then ratios else some false

def specified (x : Sale) :=
  x.servedAsMeal || usesTables x.facility || driveIn x.parking (suitable x.serving) ||
    taxableHeat x.style x.temperature

def exclusions (x : Sale) (ratios : Option Bool) : Lists.Evidence :=
  ⟨some true,.checks [(12,some x.servedAsMeal),(13,some (usesTables x.facility)),
    (14,some (driveIn x.parking (suitable x.serving))),(15,some (admission x.door)),
    (16,some x.vending),(17,sixth x ratios),(20,some (taxableHeat x.style x.temperature))]⟩

def denial (x : Sale) (ratios : Option Bool) :=
  if specified x || admission x.door || x.vending then some true else sixth x ratios

theorem listed_bars (x : Sale) (q : Option Bool) :
    Lists.read (.logic .barsAny) [12,13,14,15,16,17,20] (exclusions x q) =
      .resolved (.test .exceptionApplies) ↔ denial x q = some true := by
  rw [Lists.valid_inference,←Lists.selected]
  simp [exclusions,Lists.Values.positions,Lists.Operator.arityOk, Lists.select,
    (Lists.one_way _).2.2,denial,specified]
  grind

def exemption (x : Sale) (q : Option Bool) : Option Bool :=
  Lists.combine true [some x.humanConsumption,foodProduct x.item,(denial x q).map Bool.not]

theorem exempt_conditions (x : Sale) (q : Option Bool) :
    exemption x q = some true ↔
    x.humanConsumption ∧ foodProduct x.item = some true ∧
    x.servedAsMeal = false ∧ usesTables x.facility = false ∧
    driveIn x.parking (suitable x.serving) = false ∧ admission x.door = false ∧
    x.vending = false ∧ taxableHeat x.style x.temperature = false ∧
    (suitable x.serving = false ∨ separate x ∨ q = some false) := by
  have gate (a : Bool) (b c : Option Bool) :
      Lists.combine true [some a,b,c.map Bool.not] = some true ↔
        a ∧ b = some true ∧ c = some false := by
    cases b <;> cases c <;> simp [Lists.combine]
  simp [exemption,gate,denial,specified,sixth]; grind

theorem exception_controls (x : Sale) (q : Option Bool) (h : denial x q = some true) :
    exemption x q = some false := by simp [exemption,h,Lists.combine]

theorem no_meal_election (x : Sale) (q : Option Bool)
    (outside : specified x || admission x.door || x.vending) :
    exemption {x with election := .separatelyAccountedFullRecords} q = some false := by
  apply exception_controls
  have : specified {x with election := .separatelyAccountedFullRecords} = specified x := rfl
  simp [denial,this,outside]

-- Match the established nonvending tax engine on certified ratios.
def treatment (x : Sale) (v : Totals) (food : Bool) : California.Sales.Food :=
  ⟨food && x.humanConsumption,x.servedAsMeal,usesTables x.facility,driveIn x.parking (suitable x.serving),
    admission x.door,taxableHeat x.style x.temperature,suitable x.serving,
    v.gross,v.food,v.retail,v.specifiedRetail,separate x⟩

theorem retail_engine (x : Sale) (v : Totals) (food : Bool)
    (determined : foodProduct x.item = some food) (noMachine : x.vending = false)
    (a : v.testA = some b) :
    exemption x v.both = some (California.Sales.foodExempt (treatment x v food)) := by
  have agrees := ((stable_basis v b).mp a).2.1
  have conjunction (k l : Bool) : Lists.combine true [some k,some l] = some (k && l) := by
    cases k <;> cases l <;> decide +kernel
  have joint : v.both = some (above v.food v.gross && v.testB) := by
    simp [Totals.both,a,agrees,conjunction]
  have gate (i j k : Bool) :
      Lists.combine true [some i,some j,some k] = some (i && j && k) := by
    cases i <;> cases j <;> cases k <;> decide +kernel
  simp only [exemption,determined,joint,denial,sixth,noMachine,California.Sales.foodExempt,
    treatment,Totals.testB,above,specified]
  split <;> (try split) <;> simp only [Option.map_some,gate,Option.some.injEq]
  all_goals rw [Bool.eq_iff_iff]; simp_all <;> grind
end TaxLaw.Dine
