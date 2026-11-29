import TaxLaw.AssetRules

namespace TaxLaw.Assets
open SourceReading

/-! RTC Chapter 14 of the Personal Income Tax Law. A negative
    adoption addresses only the specified provision in the specified
    part. Resolve historical targets before using the substitutions. -/
inductive Provisions where
  | preferred301DivisionA | patent13314in1221or1231 | partVIofP | another
  deriving DecidableEq
def limitedBar (p : Provisions) := direct (fun q : Provisions => q == p) (fun _ => false)
def preferred : Article "CA:18151.5" := ⟨limitedBar .preferred301DivisionA⟩
def patentAmendment : Article "CA:18151.9" := ⟨limitedBar .patent13314in1221or1231⟩
def passive : Article "CA:18181" := ⟨limitedBar .partVIofP⟩

def sanBruno : Article "CA:18154" :=
  ⟨direct (fun x : Bool × Nat => x.1 && x.2 == 20100909) (fun _ => "federally declared for §1033")⟩

-- The §18038.5 event and old holding period must be established
-- separately. No reinstatement of the old reference for new sales.
def stateTack : Article "CA:18155.5" := ⟨direct (fun n : Nat => n > 0)
  (fun _ => HoldingEffect.includePeriod)⟩

def number1223 (start paragraph : Nat) :=
  if start ≥ 20100101 && 4 ≤ paragraph && paragraph ≤ 16 then paragraph-1 else paragraph

def references : Article "CA:18155.6" :=
  ⟨direct (fun _ : Nat × Nat => true) (fun x => number1223 x.1 x.2)⟩

theorem literal_numbers (d n : Nat) :
    (number1223 d n ≠ n ↔ 20100101 ≤ d ∧ 4 ≤ n ∧ n ≤ 16) := by
  unfold number1223; simp; grind

def adds1245 (deduction : String) := ["17252.5","17265","17266"].contains deduction

def recapture : Article "CA:18165" := ⟨direct (fun _ : String × Nat => true)
  (fun q => (adds1245 q.1, decide (20100101 ≤ q.2)))⟩

inductive Amortization where | removeAdjustment | additional | unchanged
  deriving DecidableEq

def depreciation (start : Nat) (reference : String) : Amortization :=
  let old := start < 19830101
  let removed := if old then ["former17226","former17227"] else ["17251","IRC188"]
  let added := if old then ["former17211.7","former17228.5"] else ["IRC167k"]
  if removed.contains reference then .removeAdjustment
  else if added.contains reference then .additional else .unchanged

def replacementDate : Nat → Nat
  | 19690724 | 19691231 => 19701231
  | 19700101 => 19710101
  | 19751231 => 19761231
  | 19760101 => 19770101
  | x => x

def additional : Article "CA:18171" :=
  ⟨direct (fun _ : Nat × String => true) (fun x => depreciation x.1 x.2)⟩
def date1250 : Article "CA:18171.5" := ⟨direct (fun _ => true) replacementDate⟩

theorem amortization_date :
    depreciation 19821231 "IRC167k" = .unchanged ∧
    depreciation 19830101 "IRC167k" = .additional ∧
    depreciation 19830101 "former17211.7" = .unchanged := by decide +kernel

structure OID where
  start : Nat
  issued : Nat
  terminalYear : Bool
  federalIncluded : Int
  pre1987FederalLessCA : Int
  pooled481 : Int
  taxableYearsSinceFirst1998 : Nat

structure AdjustedOID where
  beforeTerminalUseFederal : Option Int
  additionalInTerminalYear : Int
  acceleratedPoolRules : Bool
  section481QuarterDollars : Int
  deriving DecidableEq

def adjustedOID (x : OID) : AdjustedOID :=
  ⟨if x.start ≥ 19870101 && !x.terminalYear then some x.federalIncluded else none,
    if x.terminalYear && x.issued > 19841231 then x.pre1987FederalLessCA else 0,
    decide (x.start ≥ 19980101),
    if x.start ≥ 19980101 && x.taxableYearsSinceFirst1998 < 4 then x.pooled481 else 0⟩

theorem terminal (x : OID) (last : x.terminalYear = true) :
    (adjustedOID x).beforeTerminalUseFederal = none ∧
      (x.issued > 19841231 → (adjustedOID x).additionalInTerminalYear = x.pre1987FederalLessCA) := by
  simp [adjustedOID,last]; grind

-- Input is exemption of interest in this part, replacing §1275(a)(3).
def exemptBond : Article "CA:18177" := ⟨direct (fun _ : Bool => true) id⟩
def discount : Article "CA:18178" := ⟨direct (fun _ => true) adjustedOID⟩

-- Calendar year and any other state override, irrespective of loan date.
def continuingCare : Article "CA:18180" := ⟨direct (fun x : Nat × Bool => !x.2)
  (fun x => ("Apply §7872", decide (2010 ≤ x.1)))⟩

end TaxLaw.Assets
