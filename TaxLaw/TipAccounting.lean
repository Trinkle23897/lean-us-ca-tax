import TaxLaw.SoleTips
namespace TaxLaw.SoleTips
open Lean
open TaxCode.Individual

-- Section 199A(c)(4)(D) excludes the amount ALLOWABLE. After
-- the §224 net limit, return cap and MAGI reduction, the remaining
-- ordinary income of a qualified Schedule C stays in the QBI pool.
def splitAmounts (q : Trade) (p : Personal.Prepared) (m : Int) : List QBI.Amount :=
  let n := tips224 q p m
  [⟨.ordinary,true,true,net q p-n⟩,⟨.deductibleTip224,true,true,n⟩]

theorem no_double_deduction (q : Trade) (p : Personal.Prepared) (m : Int) :
    let xs := splitAmounts q p m
    (xs.map QBI.Amount.value).sum = net q p ∧
    (xs.map QBI.includeAmount).sum + tips224 q p m + partOfSE q p + q.scheduleCExpenses = gross q := by
  simp [splitAmounts,QBI.includeAmount,QBI.includible,net,profit]

def tradeBlock (q : Trade) (p : Personal.Prepared) (m : Int) :=
  QBI.asColumn {QBI.ordinary 1 0 q.w2ProperlyAllocableTimely with
    income := splitAmounts q p m, grossAll := gross q, assets := q.property}
def book (q : Trade) (p : Personal.Prepared) (m : Int) :=
  {QBI.empty with columns := [tradeBlock q p m]}

theorem federal_qbi_basis (q : Trade) (p : Personal.Prepared) (m : Int) (f : Filing) (ti : Nat) :
    (QBI.consolidate f ti (tradeBlock q p m)).allowedIncome + tips224 q p m = net q p := by
  simp [QBI.consolidate,tradeBlock,QBI.asColumn,QBI.ordinary,QBI.rejected,QBI.outside,QBI.taxPart,
    QBI.service,QBI.sstb,QBI.specified,splitAmounts,QBI.includeAmount,QBI.includible]

def claim (q : Trade) (p : Personal.Prepared) (m : Int) : Personal.Input :=
  let x := seed q
  {x with base := {x.base with household := {x.base.household with qualifiedTips := approved q p}},
          businessDeduction? := some (book q p m)}

theorem payroll_basis (q : Trade) (p : Personal.Prepared) (m : Int) :
    (claim q p m).base.household.seIncome = (gross q:Int)-q.scheduleCExpenses ∧
    (claim q p m).base.household.wages = q.before.base.household.wages ∧
    (claim q p m).selfEmployment? = (seed q).selfEmployment? := ⟨rfl,rfl,rfl⟩

def recordTip (p : Personal.Prepared) (t : Nat) :=
  {p with h := {p.h with qualifiedTips := t}}


private theorem commutes (h : Household) (v : Int) :
    withScheduleCQbi {h with qualifiedTips := v} = {withScheduleCQbi h with qualifiedTips := v} := by
  by_cases z : h.seIncome = 0 <;> simp [withScheduleCQbi,z,A.halfSeTax,A.headWages]

private theorem steps (h : Household) (v : Int) (a : Bool) (l : Option Benefits.Election) :
    Benefits.steps {h with qualifiedTips := v} a l = Benefits.steps h a l := by
  cases l <;> rfl

theorem no_agi_adjustment (q : Trade) (p : Personal.Prepared) (m : Int) (i j : Bool) :
    let y := recordTip p (approved q p)
    let us := (Personal.federal (claim q p m) y i).line
    let base := (Personal.federal (seed q) p j).line
    us.agi = base.agi ∧ us.taxableSocialSecurity = base.taxableSocialSecurity ∧
    us.seTax = base.seTax ∧ us.additionalMedicare = base.additionalMedicare := by
  let hh := withScheduleCQbi p.h
  let hh' := withScheduleCQbi (recordTip p (approved q p)).h
  have c : hh' = {hh with qualifiedTips := approved q p} := commutes p.h (approved q p)
  have g : Personal.agiSteps (claim q p m) hh' = Personal.agiSteps (seed q) hh := by
    rw [c]
    exact steps _ _ _ _
  have b : A.seTax hh' = A.seTax hh := by rw [c]; rfl
  refine ⟨?_,congrArg A.AgiSteps.ss g,?_,rfl⟩
  · exact congrArg (fun n : A.AgiSteps => n.agi - p.events.excludedWages) g
  · exact congrArg (p.events.selfEmployment?.map SE.tax).getD b
end TaxLaw.SoleTips
