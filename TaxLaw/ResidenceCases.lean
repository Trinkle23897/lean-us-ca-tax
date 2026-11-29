import TaxLaw.ResidenceLedger
namespace TaxLaw.Rebuilding
open Lean
open California
def period (n : Nat) (live : Bool) : Period := ⟨n,live,false,false,none,false⟩
def finley (firstRental : Bool) : History :=
  { before := Cases.baseline, bought := ⟨2020,1,1⟩, sold := ⟨2025,1,1⟩,
    periods := if firstRental then [period 24 false,period 24 true,period 12 false]
                             else [period 24 true,period 36 false],
    head := ⟨36,0⟩,spouse := none, reasonToSell := .none,via1031 := false,
    federalElectionOut := false,section877Applies := false,
    gross := 700000, expenses := 0, federal := ⟨380000,20000⟩,california := ⟨380000,20000⟩,
    disjointChronologyAndHomeStatusConfirmed := true,
    standardHomeGainOnlyWithNormalDepreciationAndSameAMTBasis := true }

private def recorded (x : History) := compose x ((reason x.reasonToSell).getD .none) (clock x)

set_option maxRecDepth 40000
-- Pub. 523 uses 2/5 in its example. Worksheet 3 specifies
-- day counts. Here the purchase day counts and the sale day
-- does not. The daily factor is not rounded before applying it.
theorem finley_worksheet :
    let s := recorded (finley true)
    let r := Home.compute s false
    s.periods.total = 1827 ∧ Home.nonqualified s.periods = 731 ∧
    (r.gain-r.depreciationGain)*2/5 = 120000 ∧
    r.nonqualifyingGain = 120033 ∧ r.excluded = 179967 ∧ r.recognized = 140033 ∧
    (Home.compute (recorded (finley false)) false).recognized = 70000 := by decide +kernel

def posted (didElect : Bool) : History :=
  let q : Assignment := ⟨.uniformed10_101,false,false,0,true,50,false,didElect,false,false⟩
  let away := {period 72 false with postingOfEitherSpouse := some q}
  {finley true with
    bought := ⟨2017,1,1⟩,periods := [period 24 true,away],
    federal := ⟨400000,0⟩,california := ⟨400000,0⟩}

theorem service_without_election :
    Home.nonqualified (recorded (posted true)).periods = 0 ∧
    Home.nonqualified (recorded (posted false)).periods = 0 ∧
    Home.limit false (recorded (posted true)) = 250000 ∧
    Home.limit false (recorded (posted false)) = 0 := by decide +kernel

-- Reg. §1.121-3(g), example 2. Use anniversaries in 2025.
def moved (miles : Nat) (main : Option Bool) : History :=
  let b := (burned true true).before
  {finley false with
     before := b,bought := ⟨2022,1,1⟩,spouse := some ⟨36,0⟩,
     periods := [period 24 true,{period 12 true with spousePrimary := true}],
     federal := ⟨280000,0⟩,california := ⟨280000,0⟩,
     reasonToSell := .move .spouse true (some 3) (3+miles) main}

theorem full_and_partial :
    Home.limit false (recorded (moved 50 none)) = 375000 ∧
    Home.limit false (recorded (moved 46 (some true))) = 375000 ∧
    Home.limit false (recorded (moved 46 (some false))) = 250000 := by decide +kernel
end TaxLaw.Rebuilding
