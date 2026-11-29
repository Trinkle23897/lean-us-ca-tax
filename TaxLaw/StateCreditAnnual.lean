import TaxLaw.RefundProtection
namespace TaxLaw.FilingCredit
open Lean
open TaxCode.Individual

-- SB 101 ch. 4 item 7730-001-0001, provision 5, amended by
-- AB 102 ch. 5 §217. Schedule (1), implementation and auditing.
-- The year of the return is distinct from the 2025–26 fiscal year.
structure AuditBudget where
  authorized : Bool
  overrideBp : Option Nat
  dollars : Nat
  deriving Repr, ToJson, FromJson, DecidableEq

def enacted2025 : AuditBudget := ⟨true,some 8500,36149000⟩
def effectiveBp (x : AuditBudget) := if x.authorized then x.overrideBp.getD 0 else 0

def applyBudget (x : AuditBudget) (computed3514 : California.Refundables) : Option California.Refundables :=
  match effectiveBp x with
  | 0 => some {}
  | 8500 => some computed3514
  | _ => none

theorem posted_factor_once (t : California.Refundables) : applyBudget enacted2025 t = some t := rfl

theorem authorization_required (x : AuditBudget) (t : California.Refundables)
    (missing : x.authorized = false ∨ x.overrideBp = none) :
    applyBudget x t = some {} := by
  unfold applyBudget effectiveBp
  rcases missing with h | h <;> simp [h]

/-- Raw percentage for a *separate* statutory amount. Use the
    table directly once a published return amount has been selected. -/
def applyRaw (x : AuditBudget) (unscaled : Nat) := (unscaled*effectiveBp x,10000)

def firstCA : CreditCA → Nat | .earned => 2015 | .young => 2019 | .foster => 2022
def preconditions (y : Nat) (k : CreditCA) (b : AuditBudget) :=
  firstCA k ≤ y && b.authorized

def firstCPI (y : Nat) (june : Int) : Int :=
  if y == 2018 then max 310 june else if y == 2019 then max 350 june else june

-- §17052(b),(e). Provisions (m),(n),(o) change the second range.
def primaryNominal : Nat → Nat × Nat
  | 0 => (765,3290)
  | 1 => (3400,4940)
  | 2 => (4000,6935)
  | _ => (4500,6935)

def previousPeak : Nat → Nat | 0 => 4525 | 1 => 6794 | _ => 9537
def peak25 (k : Nat) := Definitions.indexCA (previousPeak k) (firstCPI 2025 300)

theorem peak_threshold (k : Nat) :
    peak25 k = (if k = 0 then 4661 else if k = 1 then 6998 else 9823) := by
  match k with
  | 0 | 1 => decide +kernel
  | n+2 => change peak25 2 = 9823; decide +kernel

theorem carry_2024 :
    ([4674,1154,26626,34602].map (fun n => Definitions.indexCA n (firstCPI 2025 300))) =
      [4814,1189,27425,35640] := by decide +kernel

theorem former_floor (bp : Int) :
    firstCPI 2018 bp ≥ 310 ∧ firstCPI 2019 bp ≥ 350 ∧ firstCPI 2025 bp = bp := by
  simp [firstCPI]; omega

theorem state_worksheet (k : Nat) (earned agi : Int) :
    California.calEITC earned agi k =
    (if earned = agi ∨ agi < (peak25 k : Int) then California.earnedTable earned k
     else min (California.earnedTable earned k) (California.earnedTable agi k)) := by
  rw [peak_threshold]; simp only [California.calEITC]; split <;> grind

-- These are the historical UNINDEXED provisions. §17052(o)(3),(4)
-- require further indexing and a recalculated phase rate after 2019.
structure Tail where
  boundary : Nat
  creditBp : Nat
  phaseBp : Nat
  sharedPeak : Nat
  deriving DecidableEq, ToJson, FromJson, Repr

def tail17 : Nat → Tail
  | 0 => ⟨100,220,122,5354⟩ | 1 => ⟨250,310,229,9484⟩
  | 2 => ⟨250,213,345,13794⟩ | _ => ⟨250,212,349,13875⟩
def tail18 : Nat → Tail
  | 0 => ⟨103,220,108,5520⟩ | 1 => ⟨258,310,200,9778⟩
  | 2 => ⟨258,213,282,14222⟩ | _ => ⟨258,212,285,14305⟩
def tail19 : Nat → Tail
  | 0 => ⟨200,543,92,4334⟩ | 1 => ⟨505,633,288,9381⟩
  | 2 => ⟨505,420,375,14137⟩ | _ => ⟨505,415,378,14302⟩

inductive UpdateRate where | asPrinted | setZeroAt30000 | keepPriorRate
  deriving DecidableEq, Repr, ToJson

def alternateBasis (y firstWage15 n : Nat) : Option (Tail × UpdateRate) :=
  if y < 2017 then none
  else if y == 2017 then some (tail17 n,.asPrinted)
  else if y == 2018 then some (tail18 n,.asPrinted)
  else if y == 2019 then some (tail19 n,.asPrinted)
  else some (tail19 n,if y ≤ firstWage15 then .setZeroAt30000 else .keepPriorRate)

def newTail (last : Tail) (mode : UpdateRate) (bp : Int) (ftbPhase : Nat) : Tail :=
  if mode == .asPrinted then last else
    ⟨Definitions.indexCA last.boundary bp,last.creditBp,
      if mode == .keepPriorRate then last.phaseBp else ftbPhase, Definitions.indexCA last.sharedPeak bp⟩

theorem later_tail (n y wage : Nat) (a : 2020 ≤ y) (b : wage < y) (p : Tail) (bp : Int) (rate : Nat) :
    alternateBasis y wage n = some (tail19 n,.keepPriorRate) ∧
    (newTail p .keepPriorRate bp rate).phaseBp = p.phaseBp := by
  constructor
  · unfold alternateBasis; grind
  · rfl

theorem first_alternates (w k : Nat) :
    alternateBasis 2017 w k = some (tail17 k,.asPrinted) ∧
      alternateBasis 2018 w k = some (tail18 k,.asPrinted) ∧
      alternateBasis 2019 w k = some (tail19 k,.asPrinted) := ⟨rfl,rfl,rfl⟩

-- Two distinct statutory tests. The additional earned amount
-- condition is in paragraph (1), not paragraph (2).
def changeAmounts (p : Tail) (initial factor : Nat) :=
  decide (8500*initial ≤ p.boundary*factor)
def changeRates (p : Tail) (initial factor earned : Nat) :=
  changeAmounts p initial factor && p.sharedPeak ≤ earned

theorem tail_conditions (p : Tail) (raw f earned : Nat) :
    (changeRates p raw f earned ↔ 8500*raw ≤ p.boundary*f ∧ p.sharedPeak ≤ earned) ∧
    (changeAmounts p raw f ∧ ¬changeRates p raw f earned ↔
      8500*raw ≤ p.boundary*f ∧ earned < p.sharedPeak) := by
  simp [changeRates,changeAmounts]; grind
end TaxLaw.FilingCredit
