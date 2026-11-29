import TaxLaw.ScheduleR
namespace TaxLaw.Subclauses
open Lean
open TaxCode.Individual
-- Whole-year US and CA resident adults, ordinary interest, the
-- stated W-2 amounts fully subject to CA withholding, and optional
-- Title II payments with no repayments, offsets or lump elections.
-- Regular taxable disability wages here precede mandatory retirement.
structure DisabilityW2 where
  age : Nat
  finding : Option FindingR
  disabilityWages105 : Nat
  annualLeaveAndOtherWages : Nat
  deriving Repr,ToJson,FromJson
def DisabilityW2.amount (x : DisabilityW2) := x.disabilityWages105 + x.annualLeaveAndOtherWages
def DisabilityW2.person (x : DisabilityW2) : AdultR :=
  ⟨x.age,x.finding,false,[⟨x.disabilityWages105,.employer105a,true,true,false,false⟩],[]⟩
structure DisabilityHome where
  worker : DisabilityW2
  onJoint : Option DisabilityW2
  ordinaryInterest : Nat
  socialSecurity : Nat
  deriving Repr,ToJson,FromJson
def disabilityBase (x : DisabilityHome) : Personal.Input :=
  let second := (x.onJoint.map DisabilityW2.amount).getD 0
  let w := Markets.pay (x.worker.amount+second)
  let family := {w.base.household with
    head := {age:=x.worker.age}, taxableInterest:=x.ordinaryInterest, socialSecurity:=x.socialSecurity,
    filing:=if x.onJoint.isSome then .mfj else .single,
    spouse:=x.onJoint.map (fun z => {age:=z.age}), wagesSpouse:=second}
  {w with base := {w.base with household:=family}}

theorem once_as_wages (x : DisabilityHome) :
    (disabilityBase x).base.household.wages - (disabilityBase x).base.household.wagesSpouse =
    x.worker.amount ∧ x.worker.person.income = x.worker.disabilityWages105 := by
  simp [disabilityBase,Markets.pay,DisabilityW2.person,AdultR.income,Portion.income,Portion.counts,Portion.wages]

def scheduleFrom (x : DisabilityHome) (base : Personal.Output) : AnnualR :=
  let line := base.federal.line
  let untaxed := x.socialSecurity - line.taxableSocialSecurity.toNat
  let head := {x.worker.person with excluded := [⟨true,.titleII,false,false,false,untaxed⟩]}
  ⟨head,x.onJoint.map DisabilityW2.person,(disabilityBase x).base.household.filing,
    false,false,line.agi,⟨line.taxBeforeCredits.toNat,0,0,0⟩⟩
theorem social_reduction (x : DisabilityHome) (p : Personal.Output) (form : Bool) :
    (preparedR (scheduleFrom x p) form).benefitsNetOf104a4 =
       x.socialSecurity - p.federal.line.taxableSocialSecurity.toNat := by
  cases h : x.onJoint <;>
    simp [preparedR,scheduleFrom,AdultR.offset,DisabilityW2.person,Untaxed.cut,Untaxed.offsets,h]

def takeR (p : Personal.Output) (credit : Nat) : Personal.Output :=
  let u := p.federal.line
  let l := {u with
    nonrefundableCredits:=u.nonrefundableCredits+credit, incomeTaxAfterCredits:=u.incomeTaxAfterCredits-credit,
    totalTax:=u.totalTax-credit, netTax:=u.netTax-credit}
  {p with federal:={p.federal with line:=l},netTax:=p.netTax-credit}
theorem federal_only (p : Personal.Output) (v : Nat)
    (paired : p.netTax = p.federal.line.netTax+p.california.netTax)
    (room : (v:Int) ≤ p.federal.line.incomeTaxAfterCredits) :
    let r := takeR p v
    r.california = p.california ∧ r.federal.line.agi = p.federal.line.agi ∧
    r.federal.line.incomeTaxAfterCredits ≥ 0 ∧
    r.netTax + v = p.netTax ∧ r.netTax = r.federal.line.netTax + r.california.netTax := by
  simp only [takeR,true_and]; omega

structure HomeResult where
  schedule : ReturnR
  filing : Personal.Output
  deriving Repr,ToJson

def reviewedSchedule (x : DisabilityHome) (p : Personal.Output) : Except String HomeResult := do
  if x.worker.age < 25 || x.onJoint.any (·.age < 25) ||
      x.worker.amount + (x.onJoint.map DisabilityW2.amount).getD 0 > 100000 then
    throw "Use the earned-income and payroll pathways to check age, income and contribution bases."
  let result ← pensionCredit (scheduleFrom x p)
  let some v := result.credit? | throw "Different §22 readings affect the result. Check both with pensionCredit."
  if p.transition?.isSome || p.federal.line.nonrefundableCredits != 0 ||
      p.federal.line.incomeTaxAfterCredits < (v:Int) then
    throw "Recompute credit ordering and carryforwards before claiming Schedule R."
  return ⟨result,takeR p v⟩

def twoSchedules (x : DisabilityHome) : Except String HomeResult := do
  reviewedSchedule x (← Personal.calculate (disabilityBase x))
end TaxLaw.Subclauses
