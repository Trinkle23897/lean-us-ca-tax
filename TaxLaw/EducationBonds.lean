import TaxLaw.SourceReading
import TaxLaw.PersonalChecks

namespace TaxLaw.Education
open SourceReading Lean TaxCode.Individual

structure Bond where
  seriesEEorIAndPermittedOwner : Bool
  birth : Date
  issue : Date
  proceeds : Nat
  unreportedInterest : Nat
  tuitionFeesOrEligibleDeposits : Nat
  taxFreeAssistance : Nat
  forCreditsOr529Or530 : Nat
  deriving Repr, FromJson, ToJson

def costs (b : Bond) := b.tuitionFeesOrEligibleDeposits-b.taxFreeAssistance-b.forCreditsOr529Or530

def eligible (b : Bond) :=
  let anniversary := ISO.afterMonths b.birth 288
  b.seriesEEorIAndPermittedOwner && b.issue.year ≥ 1990 && anniversary.stamp < b.issue.stamp

def bounds (f : Filing) : Nat × Nat := if f == .mfj then (149250,30000) else (99500,15000)

def percentage (f : Filing) (magi : Int) : Nat :=
  let j := bounds f
  j.2 - (magi.toNat-j.1)

/-- Pub. 970 and Form 8815. Ratio of expenses to proceeds times
    the remaining income phaseout fraction. Round only at the end. -/
def exclude (b : Bond) (f : Filing) (magi : Int) :=
  if !eligible b || f == .mfs || b.proceeds == 0 then 0 else
    let product := b.unreportedInterest * min b.proceeds (costs b) * percentage f magi
    let den := b.proceeds * (bounds f).2
    min b.unreportedInterest ((2*product+den)/(2*den))

def savings : Article "US:135" :=
  ⟨direct (fun v : Bond × Filing × Int => eligible v.1 && v.2.1 != .mfs)
    (fun v => exclude v.1 v.2.1 v.2.2)⟩

theorem separate (b : Bond) (m : Int) : exclude b .mfs m = 0 := by simp [exclude]

theorem phaseout (f : Filing) (m : Int) (a : m ≥ (bounds f).1 + (bounds f).2) :
    percentage f m = 0 := by simp only [percentage]; omega

theorem interest_split (b : Bond) (f : Filing) (m : Int) :
    b.unreportedInterest - exclude b f m + exclude b f m = b.unreportedInterest := by
  simp only [exclude]; split <;> omega

structure Holder where
  income : Personal.Input
  paid : Bond
  allEligibleUsesAndNoOtherMAGIAdjustments : Bool
  deriving Repr, ToJson, FromJson
structure Benefit where
  modifiedAGI : Int
  usedExpenses : Nat
  interestExcluded : Nat
  stateSubtraction : Nat
  owner : Personal.Output
  deriving Repr, ToJson

def redeem (x : Holder) : Except String Benefit := do
  let b := x.paid
  let r := x.income
  let s := r.base.california
  let h := r.base.household
  if !x.allEligibleUsesAndNoOtherMAGIAdjustments || !b.seriesEEorIAndPermittedOwner ||
    !b.birth.valid || !b.issue.valid || b.issue.day != 1 || !(ISO.afterMonths b.birth 288).valid ||
    b.issue.year > 2025 || b.birth.stamp ≥ b.issue.stamp || 2025-b.birth.year != h.head.age ||
    b.proceeds == 0 || b.unreportedInterest > b.proceeds then
    throw "Verify Series EE/I designation, issuer month, ownership, beneficiary and adjusted education expenses"
  if s.residence.source?.isSome || r.investment.isSome || r.child.isSome || Personal.has2555 r ||
      h.taxableInterest != 0 || h.socialSecurity != 0 || h.iraContributions != 0 ||
      h.studentLoanInterest != 0 || h.marketplacePremium != 0 || s.adjustments.treasuryInterest != 0 ||
      !h.qualifiedTuition.isEmpty || r.credits.lifeLearningExpenses != 0 then
    throw "Compute education interest once, without interacting MAGIs or duplicate tuition claims"
  let y := {r with base := {r.base with household := {h with taxableInterest := b.unreportedInterest}}}
  let p ← Personal.prepare y
  let m := (Personal.agiSteps y (withScheduleCQbi p.h)).magi221
  let n := exclude b p.h.filing m
  let entered := b.unreportedInterest - n
  let base := {r.base with
    household := {h with taxableInterest := entered},
    california := {s with adjustments := {s.adjustments with treasuryInterest := entered}}}
  let out ← Personal.calculate {r with base}
  if out.federal.line.agi+n != m then throw "Resolve MAGI interactions first"
  return ⟨m,min b.proceeds (costs b),n,entered,out⟩

def couple (magi : Nat) : Holder :=
  let h := {California.Examples.worker with
    filing := .mfj, head := {age := 50}, spouse := some {age := 47},
    wages := (magi-3000 : Nat), wagesSpouse := 30000, dependents := [{age := 19,student := true}]}
  ⟨{base := {California.Examples.owner with household := h}},
    ⟨true,⟨1975,6,30⟩,⟨1999,7,1⟩,9000,3000,7650,0,0⟩,true⟩

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

theorem publication970 :
    let f := fun m => (redeem (couple m)).toOption.map
      (fun y => (y.interestExcluded,y.stateSubtraction,y.owner.california.worldAGI))
    f 90000 = some (2550,450,87000) ∧ f 164250 = some (1275,1725,161250) ∧
      f 179250 = some (0,3000,176250) := by decide +kernel

theorem before_issue :
    let k := (couple 90000).paid
    eligible k ∧ !eligible {k with birth := ⟨1975,7,1⟩} := by decide +kernel

end TaxLaw.Education
