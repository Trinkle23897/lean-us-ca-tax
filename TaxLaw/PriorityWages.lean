import TaxLaw.PrioritySALT
import TaxLaw.QBIAccount
import TaxLaw.RentalTests
namespace TaxLaw.Priority
open Lean
open Quoted

open TaxCode.Individual

theorem wage_instruction (f : Filing) (ti a b : Int) :
    interpret wageLimit (some true)
      (given wageLimitAt .computationWithinInstruction (decide (ti ≤ B.qbiThreshold f))) =
      found (if ti ≤ B.qbiThreshold f then .omitReferenceForThisComputation else .noDisplacement) ∧
    (ti ≤ B.qbiThreshold f → B.qbiPhase f ti a b = a) ∧
    (ti > B.qbiThreshold f + B.qbiRange f → B.qbiPhase f ti a b = min a b) := by
  refine ⟨?_,?_,?_⟩
  · simpa [wageLimit,Relation.issue,apply] using
      choose wageLimitAt .disregarding false "subparagraph (B)" (decide (ti ≤ B.qbiThreshold f)) (by decide)
  · intro h; simp [B.qbiPhase,h]
  · intro h
    have w : B.qbiRange f > 0 := by cases f <;> decide
    simp [B.qbiPhase,show ¬ti ≤ B.qbiThreshold f by omega,show ¬ti ≤ B.qbiThreshold f + B.qbiRange f by omega]

-- Rev. Proc. 2024-40 §3.27 and 2025-32 §3.26. The 2026
-- married-separate threshold differs from both 'all other' and
-- half the joint threshold in the published IRS table.
inductive Period where | y25 | y26
  deriving Repr,DecidableEq,FromJson,ToJson
def Period.year : Period → Nat | .y25 => 2025 | .y26 => 2026
def Period.start : Period → Filing → Int
  | .y25,f => B.qbiThreshold f
  | .y26,.mfj => 403500
  | .y26,.mfs => 201775
  | .y26,_ => 201750
def Period.band (p : Period) (f : Filing) :=
  if p = .y25 then B.qbiRange f else if f = .mfj then 150000 else 75000

-- Dollar and signed ratio conventions match the upstream 2025 worksheet.
def parts (p : Period) (f : Filing) (income : Nat) (services : Bool) (x : Int) :=
  let t := p.start f
  let w := p.band f
  if !services then x else if income ≤ t then x else
    if income < t+w then x*(t+w-income)/w else 0

def phased (p : Period) (f : Filing) (income : Nat) (profit limit : Int) :=
  let t := p.start f
  let w := p.band f
  if income ≤ t then profit else
    if income ≤ t+w ∧ limit < profit then
      profit-roundDollar ((profit-limit)*(income-t)) w else min profit limit

def laborLimit (w u : Nat) :=
  max (roundDollar (50*w) 100) (roundDollar (25*w) 100 + roundDollar (25*u) 1000)

def allowedWages (p : Period) (f : Filing) (ti amount pay basis : Nat) :=
  (phased p f ti (roundDollar (20*amount) 100) (laborLimit pay basis)).toNat

theorem matches_worksheet (f : Filing) (ti n pay basis : Nat) (svc : Bool) (x : Int) :
    parts .y25 f ti svc x = QBI.taxPart f ti svc x ∧
    allowedWages .y25 f ti n pay basis = (B.qbiComponent f ti n pay basis).toNat := by
  cases svc <;> exact ⟨rfl,rfl⟩

theorem below_start (p : Period) (f : Filing) (ti amount a b : Nat)
    (h : (ti:Int) ≤ p.start f) :
    interpret wageLimit (some true) (given wageLimitAt .computationWithinInstruction true) =
      found .omitReferenceForThisComputation ∧
    allowedWages p f ti amount a b = QBI.fifth amount := by
  constructor
  · exact choose wageLimitAt .disregarding false "subparagraph (B)" true (by decide)
  · simp [allowedWages,phased,h,QBI.fifth,roundDollar]; omega

theorem after_band (p : Period) (f : Filing) (ti : Nat) (x : Int)
    (top : p.start f+p.band f ≤ (ti:Int)) :
    parts p f ti true x = 0 ∧ parts p f ti false x = x := by
  have h : p.band f > 0 := by cases p <;> cases f <;> decide
  simp [parts,show ¬ (ti:Int) ≤ p.start f by omega,
    show ¬ (ti:Int) < p.start f + p.band f by omega]
end TaxLaw.Priority
