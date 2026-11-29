import TaxLaw.RetirementState

namespace TaxLaw.Retirement
open Lean SourceReading

/-- Traditional IRAs of *one* live owner. Form 8606 I+II.
    Pre-1987 basis is the remaining excess of federal deductions over
    California deductions, not part of the denominator or the US basis. -/
structure Basis where
  nondeductibleByYearEndUS : Nat
  nondeductibleByYearEndCA : Nat
  legacyStateUnrecovered : Nat
  nextYearTimelyNondeductible : Nat
  december31IncludingOutstandingRollovers : List Nat
  deriving Repr, ToJson, FromJson

structure Recovery where
  exemptProrated : Nat
  exemptOld : Nat
  taxable : Nat
  carryProrated : Nat
  carryOld : Nat
  deriving DecidableEq, Repr, ToJson

-- Keep the ratio as a fraction (carry all places), then round to
-- whole dollars once. One class of outflow, no same-year recharacterization.
def ratioShare (basis flow balance : Nat) :=
  let pool := flow+balance
  if pool == 0 then 0 else
    min flow (min basis ((2*flow*basis + pool)/(2*pool)))
def offset (basis old late flow balance : Nat) : Recovery :=
  let ordinary := ratioShare basis flow balance
  let special := min (flow-ordinary) old
  ⟨ordinary,special,flow-ordinary-special,basis-ordinary+late,old-special⟩

def account (x : Basis) (flow : Nat) (ca : Bool) :=
  offset (if ca then x.nondeductibleByYearEndCA else x.nondeductibleByYearEndUS)
    (if ca then x.legacyStateUnrecovered else 0) x.nextYearTimelyNondeductible
    flow x.december31IncludingOutstandingRollovers.sum

def pooledIRA : Article "US:408" :=
  ⟨direct (fun _ => true) (fun x : Basis × Nat => account x.1 x.2 false)⟩

theorem account_balance (b k late flow endBal : Nat) :
    let r := offset b k late flow endBal
    r.exemptProrated+r.carryProrated = b+late ∧
    r.exemptOld+r.carryOld = k ∧
    r.exemptProrated+r.exemptOld+r.taxable = flow := by
  simp only [offset,ratioShare]
  split <;> omega

theorem next_spring (b k june amount value : Nat) :
    (offset b k june amount value).taxable = (offset b k 0 amount value).taxable :=
  rfl

theorem all_accounts (x : Basis) (u v flow : Nat) (state : Bool) :
    account {x with december31IncludingOutstandingRollovers := [u,v]} flow state =
      account {x with december31IncludingOutstandingRollovers := [u+v]} flow state := by
  simp [account]

def forOwner (age : Nat) : Personal.Input :=
  let q := Cases.baseline
  let h := q.base.household
  {q with base := {q.base with household := {h with head := {h.head with age := age}}}}

def resident (p : Personal.Input) :=
  p.base.california.residence.source?.isNone && p.pension?.isNone && p.withdrawal.isNone &&
  !Personal.has2555 p && p.child.isNone && p.base.household.iraDistributions == 0 &&
  p.base.household.retirementContributions == 0 && p.base.household.iraContributions == 0

structure Flow where
  personal : Personal.Input
  personBorn : California.Date
  paidOn : California.Date
  pool : Basis
  amount : Nat
  convertDirectToRoth : Bool
  cashRelief : Early.Relief
  ordinaryIRAQualifiedOutflowAllAccountsAndNoOtherFlows : Bool
  deriving Repr, ToJson, FromJson

structure Posted where
  federalBasis : Recovery
  stateBasis : Recovery
  owner : Personal.Output
  deriving Repr, ToJson

def validDates (p : Personal.Input) (birth paid : California.Date) :=
  birth.valid && paid.valid2025 && birth.stamp < paid.stamp &&
    birth.year+p.base.household.head.age == 2025 && (ISO.afterMonths birth 714).valid
def post (x : Flow) : Except String Posted := do
  let p := x.personal
  let h := p.base.household
  if !x.ordinaryIRAQualifiedOutflowAllAccountsAndNoOtherFlows || !resident p ||
    !validDates p x.personBorn x.paidOn || h.iraContributions != 0 ||
    (x.convertDirectToRoth && h.head.age ≥ 73) ||
    (x.pool.legacyStateUnrecovered > 0 && x.personBorn.year > 1986) then
    throw "Verify one resident IRA owner, taxable cash or eligible direct conversion, all balances and deductions. Exclude RMD conversions, SIMPLE, QCD, inherited accounts and mixed transactions."
  let us := account x.pool x.amount false
  let ca := account x.pool x.amount true
  let extra := us.taxable-ca.taxable
  let w := Early.Withdrawal.mk .ira x.personBorn x.paidOn us.taxable extra x.cashRelief
  if !x.convertDirectToRoth && Early.underAge w && ca.taxable > us.taxable then
    throw "Larger state early withdrawal base needs a separate FTB 3805P."
  -- Early.assess already subtracts extra basis on cash distributions.
  let already := if x.convertDirectToRoth then 0 else extra
  let c := p.base.california
  let a := Personal.supportAdjustment c.adjustments ((ca.taxable:Int)+already-us.taxable)
  let base := {p.base with household := {h with iraDistributions := us.taxable},
                           california := {c with adjustments := a}}
  let y ← Personal.calculate {p with base := base,
                                        withdrawal := if x.convertDirectToRoth then none else some w}
  return ⟨us,ca,y⟩

def switchIRA (old : Nat) (roll : Bool) (extraAccount : Nat := 0) : Flow :=
  ⟨forOwner 59,⟨1966,2,3⟩,⟨2025,8,2⟩,
   ⟨12000,12000,old,0,[30000,extraAccount]⟩,10000,roll,.ordinary,true⟩
def halfBirthday : Flow := {switchIRA 2500 false with paidOn := ⟨2025,8,3⟩}
def legacyBasis : Flow :=
  {halfBirthday with pool := ⟨1000,1000,6000,0,[4000]⟩,amount := 1000}

theorem ftb_1005_table :
    let b := legacyBasis.pool
    (account b 1000 false).taxable = 800 ∧
    (account b 1000 true).taxable = 0 ∧
    (account b 1000 true).carryOld = 5200 := by decide +kernel

end TaxLaw.Retirement
