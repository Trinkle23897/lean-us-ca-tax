import TaxLaw.PersonalChecks

namespace TaxLaw.Cases
open Personal California.Examples
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

def past : History.Prior := ⟨2024,.single,true,true,true,none,none⟩

/-- 2024 net losses $10,000, 2025 gains $20,000 short and $20,000 long.
    Changing only the 2024 holding period affects the federal preference. -/
def realized (long : Bool) (beforeFloor : Int) : Input :=
  let g : Capital.Gains := if long then ⟨0,-10000⟩ else ⟨-10000,0⟩
  let ca : History.StateD := ⟨-10000,beforeFloor + 9060⟩
  let books : History.Schedules :=
    ⟨⟨g,beforeFloor⟩,⟨g,beforeFloor + 14600⟩,ca,⟨ca.net,beforeFloor + 14600⟩⟩
  {baseline with
    base := {owner with household := {worker with shortTermGains := 20000,longTermGains := 20000}},
    prior2024? := some {past with capital := some books}}

/-- 2024 federal taxable income $85,400. California $94,460.
    Imposed AMT is computed gross, even when other credits absorb part. -/
def creditEarned (against : Nat) : Input :=
  let us : Minimum.USD := ⟨85400,14600,0,none,0,0,29718,13847,0,0⟩
  let ca : Minimum.State := ⟨100000,0,0,none,7697,5331,against,0⟩
  {baseline with prior2024? := some {past with minimum := some ⟨us,ca⟩}}

def seniorLoss : Input :=
  {baseline with
    prior2024? := some past,
    base := {owner with household := {worker with head := {age := 67}, wages := 22000,longTermGains := -10000}}}

def progress (x : Input) := (result x).bind (·.transition?)

-- The published IRS example uses two dispositions with distinct AMT basis.
theorem iso_to_next_year :
    (progress {isoBoth with prior2024? := some past}).map (fun t => t.to2026.federalAMT) =
      some ⟨22000,40000⟩ := by decide +kernel

theorem prior_negative :
    (progress (realized false (-2000))).map (fun t =>
      (t.opening.losses.federal.short, t.opening.losses.federalAMT.short, t.opening.losses.california)) =
      some (9000,7000,7000) := by decide +kernel

theorem signed_2024 :
    (Minimum.openAccount .californiaPerson 100 400 500 0).available = 200 ∧
    (Minimum.openAccount .federalPerson 100 600 400 0).available = 0 := by decide +kernel

theorem duration_changes_federal :
    let taxes := fun long => (result (realized long 82400)).map (fun y =>
      (y.federal.line.netTax,y.california.netTax,y.netTax))
    taxes false = some (19315,8124,27439) ∧ taxes true = some (19817,8124,27941) := by decide +kernel

-- This counterfactual uses the withdrawn instruction. It is not an election.
theorem correction_reaches_bill :
    (progress (creditEarned 500)).map (fun y => (y.federalMTC,y.californiaMTC)) =
      some (⟨15871,10361,5510⟩,⟨2366,2366,0⟩) ∧
    (result (creditEarned 500)).map Output.netTax = some 5784 ∧
    (result {baseline with
      base := {owner with california := {owner.california with claims := {priorAMT := 1866}}},
      credits := {priorAMTAvailable8801Line21 := 15871}}).map Output.netTax = some 6284 := by decide +kernel

theorem compare151 :
    (progress seniorLoss).map (fun y => (y.to2026.federal,y.without151IfDifferent?)) =
      some (⟨0,7000⟩,some ⟨0,10000⟩) := by decide +kernel

def transitions : List (String × Input) :=
  [("short-carry",realized false 82400), ("long-carry",realized true 82400),
   ("under-zero",realized false (-2000)), ("iso-closing",{isoBoth with prior2024? := some past}),
   ("credit-earned",creditEarned 0), ("credit-offset",creditEarned 500), ("senior-loss",seniorLoss)]
end TaxLaw.Cases
