import TaxLaw.CareVenue
namespace TaxLaw.JointCondition
open Lean
open TaxCode.Individual
open California (percent)
-- §21(g) overlays the pre-2026 text; do not apply the 2021
-- substitutions to the 2026 text of §21(a)(2).
def pct2021 (agi : Int) :=
  let floor := max 0 (20-D.ceilDiv (D.pos (agi-400000)) 2000)
  max floor (50-D.ceilDiv (D.pos (agi-125000)) 2000)

def pctUS (year : Nat) (joint : Bool) (agi : Int) :=
  if year == 2021 then pct2021 agi
  else if year ≥ 2026 then D.cdccPercent2026 joint agi else D.cdccPercent2025 agi

def pctState (year : Nat) (agi : Int) : Int :=
  if agi > 100000 || year < 2000 then 0 else
  if year < 2003 then (if agi ≤ 40000 then 63 else if agi ≤ 70000 then 53 else 42)
  else (if agi ≤ 40000 then 50 else if agi ≤ 70000 then 43 else 34)

def limitCare (state : Bool) (y n excluded : Nat) :=
  (if !state && y == 2021 then 8000 else 3000)*min 2 n - excluded

theorem special_2021 (agi : Int) (joint : Bool) (x : Nat) :
    (pctUS 2021 joint agi = 0 ↔ agi > 438000) ∧
    (pctUS 2021 joint agi = 50 ↔ agi ≤ 125000) ∧
    limitCare false 2021 2 x = 16000-x ∧ limitCare true 2021 2 x = 6000-x := by
  simp [pctUS,pct2021,D.ceilDiv,D.pos,limitCare]; omega

theorem actual_year (agi : Int) (f : Filing) (n x : Nat) :
    pctUS 2025 (f == .mfj) agi = D.cdccPercent2025 agi ∧
    (20 ≤ pctUS 2025 (f == .mfj) agi ∧ pctUS 2025 (f == .mfj) agi ≤ 35) ∧
    pctUS 2026 (f == .mfj) agi = D.cdccPercent2026 (f == .mfj) agi ∧
    (20 ≤ pctUS 2026 (f == .mfj) agi ∧ pctUS 2026 (f == .mfj) agi ≤ 50) ∧
    (limitCare false 2025 n x : Int) = D.cdccDollarLimit n x := by
  refine ⟨rfl,D.cdcc2025_pct_bounds _,rfl,?_,?_⟩
  · simp [pctUS,D.cdccPercent2026,D.ceilDiv,D.pos]
    split <;> omega
  · simp [limitCare,D.cdccDollarLimit,D.pos]; split <;> grind

theorem state_thresholds (agi : Int) (since2000 : 2000 ≤ year) :
    (pctState year agi = 0 ↔ 100000 < agi) ∧
    (pctState year agi = 53 ↔ year < 2003 ∧ 40000 < agi ∧ agi ≤ 70000) ∧
    (pctState year agi = 43 ↔ 2003 ≤ year ∧ 40000 < agi ∧ agi ≤ 70000) := by
  unfold pctState; grind

-- §21(h) covers payments to territories and prevents a second
-- federal credit even where a local benefit is merely available.
inductive Possession where
  | appliesUnitedStatesCodeByReference (certifiedLoss : Nat) (individualAllowed : Bool)
  | nonMirror (approvedPromptPlan : Bool) (estimatedAssistance : Nat) (eligibleUnderPlan : Bool)
  | neither

def federalGrant : Possession → Nat
  | .appliesUnitedStatesCodeByReference n _ | .nonMirror true n _ => n
  | _ => 0

def overlap : Possession → Bool
  | .appliesUnitedStatesCodeByReference _ e | .nonMirror true _ e => e
  | _ => false

-- Congress treats the grant as a refund for 31 USC §1324.
def allocate2021 (p : Possession) (eitherSpouseAbodeInUSOverHalf : Bool) (calculated : Nat) :=
  let amount := if overlap p then 0 else calculated
  (federalGrant p,if eitherSpouseAbodeInUSOverHalf then (amount,0) else (0,amount))

theorem territory_relief (p : Possession) (resides : Bool) (tax dollars : Nat) :
    let a := allocate2021 p resides dollars
    a.1 = federalGrant p ∧ (overlap p → a.2 = (0,0)) ∧
    (!overlap p → a.2.1+min a.2.2 tax = if resides then dollars else min dollars tax) ∧
    (∀ n e, federalGrant (.nonMirror false n e) = 0) := by
  simp [allocate2021]; grind [federalGrant]

-- The Secretary's mandate concerns necessary implementing
-- regulations. It is not an additional personal eligibility test.
def regulationDuty21f (necessaryToCarryOutSection : Bool) :=
  if necessaryToCarryOutSection then some "Treasury shall prescribe" else none

theorem care_rulemaking (necessary : Bool) :
    (regulationDuty21f necessary).isSome ↔ necessary := by cases necessary <;> decide
end TaxLaw.JointCondition
