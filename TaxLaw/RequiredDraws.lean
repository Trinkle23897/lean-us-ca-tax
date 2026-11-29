import TaxLaw.AccountBasis

namespace TaxLaw.Retirement
open Lean SourceReading
open California (Date)

/-- IRS Pub. 590-B, Appendix B, Table III (2025), in tenths. -/
def lifeTenths (age : Nat) :=
  if age < 72 then 0 else
    ([274,265,255,246,237,229,220,211,202,194,
      185,177,168,160,152,144,137,129,122,115,
      108,101,95,89,84,78,73,68,64,60,
      56,52,49,46,43,41,39,37,35,34,
      33,31,30,29,28,27,25,23] : List Nat)[age-72]?.getD 20

def centsUp (n d : Nat) := (n+(d-1))/d

theorem adequate_minimum (n d paid : Nat) (h : 0 < d) :
    centsUp n d ≤ paid ↔ n ≤ paid*d := by
  unfold centsUp
  have a := Nat.div_lt_iff_lt_mul (x := n+(d-1)) (y := paid+1) h
  rw [Nat.add_mul,Nat.one_mul] at a
  omega

-- Applies to 2025 live owners following the uniform lifetime table.
-- Arithmetic done before rounding up to the first sufficient cent.
def annualRequired (age : Nat) (allCompatibleIRABalancesCents : List Nat) :=
  if age < 73 then 0 else centsUp (allCompatibleIRABalancesCents.sum*10) (lifeTenths age)
def due (age : Nat) : Option Date :=
  if age < 73 then none else some (if age == 73 then ⟨2026,4,1⟩ else ⟨2025,12,31⟩)

-- §401(a)(9)(C). Specified age year established separately. No §409(d)
-- or uniform-earlier-date plan election. A missing retirement date means
-- still working. IRA is separate from governmental and church plans.
inductive Arrangement where | ira | private401 | publicOrChurch | designatedRoth
  deriving DecidableEq
def first (kind : Arrangement) (stockOrVoteBP ageYear : Nat) (retired : Option Nat) : Option Date :=
  if kind == .designatedRoth then none else
    let start := if kind == .ira || (kind == .private401 && stockOrVoteBP > 500)
      then some ageYear else retired.map (max ageYear)
    start.map fun y => ⟨y+1,4,1⟩
def beginning : Article "US:401" :=
  ⟨direct (fun _ => true)
    (fun x : Arrangement × Nat × Nat × Option Nat => first x.1 x.2.1 x.2.2.1 x.2.2.2)⟩

theorem retirement_exception (year : Nat) :
    first .private401 500 year none = none ∧
    first .private401 501 year none = some ⟨year+1,4,1⟩ ∧
    first .publicOrChurch 501 year none = none ∧
    first .designatedRoth 501 year (some year) = none := by simp [first]

structure Correction where
  deficiencyNotice : Option Date := none
  assessment : Option Date := none
  samePlanCorrectedOn : Option Date := none
  amountCorrectedCents : Nat := 0
  reducedReturnSubmitted : Option Date := none
  reasonableErrorStepsAndFullWaiverGranted : Bool := false
  deriving Repr,ToJson,FromJson

-- §4974(e)(2), calendar-year taxpayer, missed December 2025 deadline.
def closes (c : Correction) : Date :=
  let last := Date.mk 2027 12 31
  let a := c.assessment.getD last
  let b := c.deficiencyNotice.getD last
  let n := if a.stamp ≤ b.stamp then a else b
  if n.stamp < last.stamp then n else last

def inWindow (w : Correction) (d : Option Date) :=
  d.any (fun t => t.year ≥ 2026 && t.stamp ≤ (closes w).stamp)

def healed (w : Correction) (short : Nat) :=
  short ≤ w.amountCorrectedCents && inWindow w w.samePlanCorrectedOn &&
    inWindow w w.reducedReturnSubmitted

def rate4974 (w : Correction) (short : Nat) :=
  if w.reasonableErrorStepsAndFullWaiverGranted || short == 0 then 0
  else if healed w short then 10 else 25

def levy4974 (w : Correction) (short : Nat) := (short * rate4974 w short + 5000)/10000
def missedDraw : Article "US:4974" :=
  ⟨direct (fun x : Correction × Nat => decide (x.2 > 0)) (fun x => levy4974 x.1 x.2)⟩

theorem correction_requires_both (c : Correction) (n : Nat) :
    rate4974 c n = 10 ↔
      c.reasonableErrorStepsAndFullWaiverGranted = false ∧ n > 0 ∧
      n ≤ c.amountCorrectedCents ∧ inWindow c c.samePlanCorrectedOn ∧ inWindow c c.reducedReturnSubmitted := by
  simp [rate4974,healed]; grind

theorem actual_waiver (c : Correction) (s : Nat) (h : c.reasonableErrorStepsAndFullWaiverGranted) :
    levy4974 c s = 0 := by simp [levy4974,rate4974,h]
end TaxLaw.Retirement
