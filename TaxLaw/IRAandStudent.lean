import TaxLaw.IndividualIRA

namespace TaxLaw.Adjustment
open TaxCode.Individual Lean

structure Adjustments where
  base : Personal.Input
  head : Deposit
  spouse : Option Deposit
  separatedSpouseCovered : Bool
  loans : List Interest
  /-- Full-year ordinary wages only as compensation, same treatment
      under state law, no MAGI additions, deduction or filing relief;
      contributions, 8880 eligibility and all other Roth limits
      confirmed. Neither IRA appears in the starting aggregates. -/
  depositsCoverageAndNoOtherEffectsConfirmed : Bool
  deriving Repr, ToJson, FromJson

structure Effect where
  magi219 : Int
  head : Limit
  spouse : Option Limit
  iraDeducted : Nat
  magi221 : Int
  loanDeducted : Int
  owner : Personal.Output
  deriving Repr, ToJson

/-- Before the cap and phase-out, §221(e)(1) subtracts the
    earnings component of qualifying §529(c)(9) distributions
    from the year's total. A payment may retire principal on one
    loan while another loan bears all the interest. -/
def pre529 (v : Interest) : Nat :=
  if qualifying v then v.interestPaid - v.otherDeductibleOrExcluded127 else 0

def annualInterest (loans : List Interest) : Nat :=
  (loans.map pre529).sum - (loans.map Interest.earningsFrom529LoanRepayment).sum

def normalDeadline : Date := ⟨2026,4,15⟩

def calculate (x : Adjustments) : Except String Effect := do
  let b := x.base
  let h := b.base.household
  let f := h.filing
  let m := b.elections.mfsApartAllYear
  if !x.depositsCoverageAndNoOtherEffectsConfirmed || x.spouse.isSome != (f == .mfj) ||
      (x.separatedSpouseCovered && f != .mfs) || h.socialSecurity != 0 ||
      h.iraContributions != 0 || h.studentLoanInterest != 0 || h.activeParticipant ||
      h.canBeClaimedAsDependent || h.wages < h.wagesSpouse || h.wagesSpouse < 0 ||
      h.seIncome != 0 || h.iraDistributions != 0 || b.child.isSome || Personal.has2555 b ||
      b.base.california.residence.source?.isSome || b.selfEmployment?.isSome ||
      b.option.isSome || b.alimony.isSome || b.pension?.isSome ||
      x.loans.any (fun v => v.otherDeductibleOrExcluded127 > v.interestPaid) then
    throw "Review contribution owner, eligibility, compensation, modified AGI, coverage, loan use and duplicate reductions"
  let original ← Personal.calculate b
  let magi := original.federal.line.agi
  let us := (h.wages-h.wagesSpouse).toNat
  let them := h.wagesSpouse.toNat
  let spPaid := (x.spouse.map paid).getD 0
  let anyCoverage := (x.spouse.map Deposit.activeParticipant).getD x.separatedSpouseCovered
  let p : Person := ⟨x.head,anyCoverage,h.head.age,us,them,spPaid,f,m,magi,normalDeadline⟩
  if !admissible p then throw "Review head's IRA deposits, due date, tax year or excess"
  let r := ira p
  let mut sp := none
  if let some c := x.spouse then
    let some person := h.spouse | throw "Missing spouse"
    let k : Person := ⟨c,x.head.activeParticipant,person.age,them,us,paid x.head,f,m,magi,normalDeadline⟩
    if !admissible k then throw "Review spouse's IRA deposits, due date, tax year or excess"
    sp := some (ira k)
  let deduction := r.deductible + (sp.map Limit.deductible).getD 0
  let post := {h with
    iraContributions := deduction, studentLoanInterest := annualInterest x.loans,
    retirementContributions := h.retirementContributions + paid x.head + spPaid}
  let loanBase := magi-deduction
  let loan := LoanRounding.forHousehold post loanBase
  let taxes ← Personal.calculate {b with
    base := {b.base with household := post},
    credits := {b.credits with spouseSavings := b.credits.spouseSavings+spPaid}}
  if taxes.federal.line.agi != loanBase-loan then
    throw "The simple two-adjustment worksheet does not reproduce AGI"
  return ⟨magi,r,sp,deduction,loanBase,loan,taxes⟩

def deposit (active : Bool) : Deposit := ⟨true,normalDeadline,active,7000,0,0⟩
def example590 (other : Bool) : Adjustments :=
  let h := {California.Examples.worker with
    filing := .mfj, head := {age := 39}, spouse := some {age := 39},
    wages := 117500, wagesSpouse := 51500, taxableInterest := 9000}
  let b := Cases.baseline
  ⟨{b with base := {b.base with household := h}},deposit true,some (deposit other),false,[],true⟩

def combined (active : Bool) : Adjustments :=
  let b := Cases.baseline
  let h := {b.base.household with wages := 92500}
  let v : Interest := ⟨true,true,true,true,false,3000,0,500⟩
  ⟨{b with base := {b.base with household := h}},deposit active,none,false,[v],true⟩

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

/-- Pub. 590-A Example 1 prints $6,825 before rounding despite
    Worksheet 1-2 line 4. §219(g)(2)(C) rounds the reduction down. -/
theorem worksheet_difference :
    (calculate (example590 false)).toOption.map (fun y =>
      (y.magi219, y.head.deductible, y.iraDeducted-13825)) = some (126500,6830,5) ∧
    (calculate (example590 true)).toOption.map (·.iraDeducted) = some 13660 := by decide +kernel

theorem sequential :
    let examine := fun a => (calculate (combined a)).toOption.map
      (fun z => (z.iraDeducted,z.magi221,z.loanDeducted))
    examine true = some (0,92500,1250) ∧ examine false = some (7000,85500,2417) := by decide +kernel

end TaxLaw.Adjustment
