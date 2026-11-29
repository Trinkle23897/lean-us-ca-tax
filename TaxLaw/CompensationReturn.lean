import TaxLaw.DeferredCompensation

namespace TaxLaw.Remuneration
open Lean TaxCode.Individual

inductive Event
  | stock (property : Grant)
  | life (policy : Life)
  | deferred (plan : Deferred)
  deriving Repr, ToJson, FromJson

structure Effect where
  stock? : Option Stock := none
  wageAddition : Nat
  fedAdditional : Nat := 0
  caAdditional : Nat := 0
  deriving Repr, ToJson, DecidableEq

def effect (age : Nat) : Event → Except String Effect
  | .stock x => do
    if !complete x then throw "Review actual stock transfer, exceptions, valuations, election and recognition dates"
    let v := stock x
    return {stock? := some v, wageAddition := v.wageThisYear}
  | .life x => do
    let p := x.plan
    if x.age != age || x.fullMonths == 0 || x.fullMonths > 12 ||
      p.participants == 0 || p.participants > p.employees || p.nonKey > p.participants ||
      (if x.keyEmployee416 then p.nonKey == p.participants else p.nonKey == 0) then
      throw "Check year-end age, coverage periods, plan headcount and key employee classification"
    return {wageAddition := (insurance x + 500)/1000}
  | .deferred x => do
    if x.year != 2025 || x.includedBefore > x.vestedDeferralsAllYears ||
        (accelerated x == 0 && x.usPremiumInterest + x.caPremiumInterest != 0) then
      throw "Review affected deferrals, prior inclusions and premium interest"
    return {wageAddition := accelerated x, fedAdditional := increase false x, caAdditional := increase true x}

structure Case where
  income : Personal.Input
  employee : Event
  /-- Base box 1 excludes this event in both jurisdictions. If boxes
      3/5 differ, the final payroll bases must be entered separately. -/
  headWagesAndPayrollAllocationReviewed : Bool
  deriving Repr, ToJson, FromJson

structure Result where
  event : Effect
  owner : Personal.Output
  deriving Repr, ToJson

def schedule2 (p : Personal.Output) (amount : Nat) : Personal.Output :=
  let u := p.federal.line
  let line := {u with netTax := u.netTax + amount, totalTax := u.totalTax + amount}
  {p with netTax := p.netTax + amount, federal := {p.federal with line}}

theorem tax_balance (p : Personal.Output) (amount : Nat)
    (h : p.netTax = p.federal.line.netTax + p.california.netTax) :
    let t := schedule2 p amount
    t.netTax = t.federal.line.netTax + t.california.netTax ∧
    t.federal.line.agi = p.federal.line.agi := by
  constructor
  · change p.netTax + amount = p.federal.line.netTax + amount + p.california.netTax
    omega
  · rfl

def calculate (c : Case) : Except String Result := do
  let x := c.income
  let s := x.base.california
  let h := x.base.household
  if !c.headWagesAndPayrollAllocationReviewed || s.residence.source?.isSome ||
      x.child.isSome || Personal.has2555 x || x.option.isSome || x.selfEmployment?.isSome ||
      h.seIncome != 0 || s.claims.earned.isSome || s.otherTax63 != 0 then
    throw "Use an employee and full-year California resident with wages entered once and reviewed payroll bases"
  let e ← effect h.head.age c.employee
  let base := {x.base with
    household := {h with wages := h.wages + e.wageAddition},
    california := {s with otherTax63 := e.caAdditional}}
  let taxes ← Personal.calculate {x with base}
  return ⟨e,schedule2 taxes e.fedAdditional⟩

/-- Pub. 15-B Tom. Plan counts and the rest of the return are synthetic. -/
def tom (key : Bool) : Life :=
  ⟨⟨200,100,80,false,true,false⟩, key,45,200000,12,false,false,false,45000,10000⟩
def life (key : Bool) : Case :=
  let h := {California.Examples.worker with head := {age := 45}}
  ⟨{base := {California.Examples.owner with household := h}},.life (tom key),true⟩

def issue (day : Option Date) : Grant :=
  ⟨some ⟨⟨2025,3,13⟩,11000⟩,1000,some ⟨⟨2025,10,30⟩,71000⟩,
    some ⟨⟨2025,7,2⟩,51000⟩,day,[],true⟩

def restricted (choose : Bool) : Case :=
  ⟨Cases.baseline,.stock (issue (if choose then some ⟨2025,4,14⟩ else none)),true⟩
def promised : Case := ⟨Cases.baseline,.stock ⟨none,0,none,none,none,[],false⟩,true⟩
def failedPlan (affected : Bool) : Case :=
  let bases := Wages.Earners.mk ⟨130000,130000⟩ ⟨0,0⟩
  ⟨{Cases.baseline with wageBases := some bases},.deferred ⟨2025,affected,true,30000,0,0,0,0⟩,true⟩

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

theorem monday_timely :
    complete (issue (some ⟨2025,4,14⟩)) = true ∧
    complete (issue (some ⟨2025,4,15⟩)) = false ∧
    complete (issue (some ⟨2025,3,12⟩)) = true := by decide +kernel

theorem wages_and_cost :
    let f := fun c => (calculate c).toOption.map
      (fun v => (v.owner.federal.line.agi,v.owner.california.worldAGI,v.event.stock?.bind Stock.basisAtYearEnd))
    f (restricted true) = some (110000,110000,some 11000) ∧
    f (restricted false) = some (150000,150000,some 51000) ∧
    f promised = some (100000,100000,none) := by decide +kernel

theorem tom_publication :
    insurance (tom false) = 170000 ∧ insurance (tom true) = 350000 ∧
    (calculate (life false)).toOption.map (·.owner.federal.line.agi) = some 100170 := by decide +kernel

theorem deferral_levies :
    (calculate (failedPlan true)).toOption.map (fun y =>
       (y.owner.federal.line.agi,y.event.fedAdditional,y.owner.california.otherTaxes)) =
    some (130000,6000,1500) := by decide +kernel

end TaxLaw.Remuneration
