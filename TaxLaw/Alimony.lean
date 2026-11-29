import California.Year

namespace TaxLaw.Alimony
open California Lean

/-! Former IRC §§71 and 215, TCJA §11051(c), RTC §§17091 and
    17201.3. Calendar 2025. One instrument, payments already determined
    to be under it, no §682 trust or retroactive changes. The facts about
    legal separation, survival of liability, attribution of child-related
    reductions, and the effective date of a revision must be supplied. -/
inductive Document | decreeOrIncident | writtenSeparation | supportOrder | other
  deriving DecidableEq, ToJson, FromJson, Repr

structure Revision where
  modified : Date
  expresslyElectFederal : Bool
  expresslyElectCalifornia : Bool
  deriving ToJson, FromJson, Repr

structure Instrument where
  executed : Date
  document : Document
  revisions : List Revision := []
  deriving ToJson, FromJson, Repr

def cutoff (ca : Bool) : Nat := if ca then 20251231 else 20181231

def elected (a : Instrument) (ca : Bool) (day : Date) :=
  a.revisions.any fun r => cutoff ca < r.modified.stamp && r.modified.stamp ≤ day.stamp &&
    (if ca then r.expresslyElectCalifornia else r.expresslyElectFederal)

def old (a : Instrument) (ca : Bool) (day : Date) : Bool :=
  a.executed.stamp ≤ day.stamp && a.executed.stamp ≤ cutoff ca && !elected a ca day

theorem changes_must_elect (a : Instrument) (ca : Bool) (day : Date)
    (prior : a.executed.stamp ≤ cutoff ca) (inForce : a.executed.stamp ≤ day.stamp) :
    old a ca day = false ↔ ∃ r ∈ a.revisions,
      cutoff ca < r.modified.stamp ∧ r.modified.stamp ≤ day.stamp ∧
        (if ca then r.expresslyElectCalifornia else r.expresslyElectFederal) = true := by
  simp [old,elected,prior,inForce,and_assoc]

theorem split_window (a : Instrument) (d : Date) (post : 20181231 < a.executed.stamp)
    (paid : a.executed.stamp ≤ d.stamp) (onTime : d.stamp ≤ 20251231) :
    old a false d = false ∧ old a true d = true := by
  have valid : elected a true d = false := by
    simp [elected,cutoff]
    grind
  simp [old,cutoff,paid,valid]
  omega

structure Payment where
  day : Date
  /-- Money paid under this instrument, including eligible third-party
      payments on behalf of the spouse. Noncash transfers are omitted. -/
  cash : Nat
  fixedChildDue : Nat := 0
  additionalChildReduction : Nat := 0
  fixedShareOfIncomeForThreeYears : Nat := 0
  toOrForSpouseOrFormerSpouse : Bool := true
  excludedByDesignation : Bool := false
  legallySeparatedByDecree : Bool := false
  sameHousehold : Bool := false
  liabilityOrSubstituteAfterDeath : Bool := false
  filingJointWithRecipient : Bool := false
  deriving ToJson, FromJson, Repr

def eligible (form : Document) (p : Payment) : Bool :=
  form != .other && p.toOrForSpouseOrFormerSpouse && !p.excludedByDesignation &&
    !(p.legallySeparatedByDecree && p.sameHousehold) &&
    !p.liabilityOrSubstituteAfterDeath && !p.filingJointWithRecipient

def spousal (p : Payment) := p.cash - (p.fixedChildDue + p.additionalChildReduction)

theorem priority_children (p : Payment) :
    spousal p + min p.cash (p.fixedChildDue+p.additionalChildReduction) = p.cash ∧
      (spousal p = 0 ↔ p.cash ≤ p.fixedChildDue + p.additionalChildReduction) := by
  unfold spousal; omega

def taxable (a : Instrument) (ca : Bool) (p : Payment) : Nat :=
  if eligible a.document p && old a ca p.day then spousal p else 0

def tracked (a : Instrument) (ca : Bool) (p : Payment) : Nat :=
  if a.document = .supportOrder then 0 else taxable a ca p - p.fixedShareOfIncomeForThreeYears

/-- Worksheet 1. Work in half dollars, round the final inclusion once. -/
def excess (first second third : Nat) :=
  let over2 := second - (third+15000)
  let twice1 := 2*first - (second-over2+third+30000)
  over2 + (twice1+1)/2

theorem zero_recovery (a b c : Nat) :
    excess a b c = 0 ↔ b ≤ c+15000 ∧ 2*a ≤ b+c+30000 := by simp only [excess]; omega

theorem worksheet_504 : excess 50000 39000 28000 = 1500 := by decide

structure Support where
  instrument : Instrument
  payer : Bool
  payments : List Payment
  ceasedOnDeathOrPayeeRemarriage : Bool
  verifiedCompleteHistoryTinNoTrustOrOtherInstruments : Bool
  deriving ToJson, FromJson, Repr

def total (s : Support) (ca onlyTracked : Bool) (year : Nat) : Nat :=
  let ps := s.payments.filter (fun p => p.day.year = year)
  (ps.map fun p => if onlyTracked then tracked s.instrument ca p else taxable s.instrument ca p).sum

def firstYear (s : Support) (ca : Bool) : Nat :=
  s.payments.foldl (fun first p =>
    if tracked s.instrument ca p = 0 then first else min first p.day.year) 9999

def recapture (s : Support) (ca : Bool) :=
  if firstYear s ca = 2023 && !s.ceasedOnDeathOrPayeeRemarriage then
    excess (total s ca true 2023) (total s ca true 2024) (total s ca true 2025) else 0

structure Effect where
  current : Nat
  recovered : Nat
  included : Nat
  deducted : Nat
  change : Int
  deriving Repr, ToJson

def post (payer : Bool) (current recover : Nat) : Effect :=
  let (inclusion, deduction) := if payer then (recover,current) else (current,recover)
  ⟨current,recover,inclusion,deduction,(inclusion:Int)-deduction⟩

theorem reciprocal (n r : Nat) :
    (post true n r).change + (post false n r).change = 0 ∧
      (post true n r).deducted = (post false n r).included := by simp [post]; omega

def compute (s : Support) (ca : Bool) :=
  post s.payer (total s ca false 2025) (recapture s ca)

structure Both where
  federal : Effect
  california : Effect
  stateDifference : Int
  deriving Repr, ToJson

def calculate (s : Support) (joint : Bool) : Except String Both := do
  let a := s.instrument
  if !s.verifiedCompleteHistoryTinNoTrustOrOtherInstruments ||
      !a.executed.valid || a.executed.year < 1987 || a.executed.year > 2025 ||
      a.revisions.any (fun m => !m.modified.valid || m.modified.stamp < a.executed.stamp ||
        m.modified.year > 2025) then
    throw "Review support instrument, history since first payment, identification, trusts and revisions"
  if s.payments.any (fun p => !p.day.valid || p.day.stamp < a.executed.stamp ||
      p.day.year > 2025 || (p.day.year = 2025 && p.filingJointWithRecipient && !joint) ||
      p.fixedShareOfIncomeForThreeYears > spousal p) then
    throw "Review support dates, joint filing and allocation of variable and child support"
  if firstYear s false = 2023 && elected a false ⟨2025,12,31⟩ then
    throw "Review recapture across a change to the federal repeal regime"
  let federal := compute s false
  let california := compute s true
  return ⟨federal,california,california.change - federal.change⟩

end TaxLaw.Alimony
