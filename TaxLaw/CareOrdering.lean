import TaxLaw.AnnualCareBook
namespace TaxLaw.JointCondition
open Lean
open TaxCode.Individual California Personal
def careFigures (state : Bool) (x : CareFile) (a : Award) : California.Care :=
  let n := persons state x
  let (w,sp) := earnings (status x) n x.yearInOrder
  let old := if state then x.paidLateState else x.paidLateUS
  ⟨n,(costs state x).sum-a.excluded,w+a.taxable,sp,a.excluded,(old.map (catchUp state)).getD 0⟩

def withAssistance (x : CareFile) (a : Award) :=
  let b := x.before.base
  {x.before with base := {b with household := {b.household with wages := b.household.wages+a.taxable}}}

def stateSheet (x : CareFile) (a : Award) (p : Prepared) :=
  let ca := if status x == .mfs then none else some (careFigures true x a)
  {p with state := {p.state with claims := {p.state.claims with care := ca}}}

def tentativeUS (f : Filing) (s : California.Care) (agi : Int) :=
  D.cdcc2025 f s.persons s.expenses s.excludedBenefits s.ownEarnings s.jointSpouseEarnings agi +
    s.priorYearCredit

theorem schedule_order (f : Filing) (c : California.Care) (i : Input) (p : Prepared) (it : Bool) :
    let u := federalWorksheet (some (f,c)) 0 health2025 i p it
    u.line.agi = (federal i p it).line.agi ∧
    u.line.cdcc = D.used (u.line.taxBeforeCredits-u.audit.regularFTC) (tentativeUS f c u.line.agi) := by
  exact ⟨rfl,rfl⟩

theorem both_elections (f : Filing) (c : California.Care) (i : Input) (p : Prepared) :
    let u := combineElections i p (federalWorksheet (some (f,c)) 0 health2025 i p)
    u.netTax = u.federal.line.netTax+u.california.netTax ∧
    u.federal.line.cdcc =
      D.used (u.federal.line.taxBeforeCredits-u.federal.audit.regularFTC) (tentativeUS f c u.federal.line.agi) := by
  refine ⟨rfl,?_⟩
  unfold combineElections
  cases i.base.federalItemize with
  | some b => exact (schedule_order f c i p b).2
  | none =>
    dsimp only
    unfold cheaper
    split
    · exact (schedule_order f c i p false).2
    · exact (schedule_order f c i p true).2

def stateUsed (s : StateLine) (otherTax : Nat) (allowed : Int) :=
  aboveMinimum (s.source.regular-s.exemptionCredit+otherTax) s.source.tmt allowed

theorem charged_first (h : Household) (s : California.Facts) (agi taxSS : Int) (choice : Option Bool) :
    let y := individual h s agi taxSS choice
    let allowed := (s.claims.care.map fun k => careCredit k h.filing agi).getD 0
    let before := y.source.regular-y.exemptionCredit+s.otherTax34
    let used := stateUsed y s.otherTax34 allowed
    let extra := aboveMinimum (before-used) y.source.tmt (min s.claims.businessA 5000000)
    let prior := aboveMinimum (before-used-extra) y.source.tmt s.claims.priorAMT
    y.creditsUsed.aboveTMT = used+extra+prior := rfl

def combinedCare (x : CareFile) (a : Award) (prep : Prepared) :=
  let i := withAssistance x a
  let p := stateSheet x a prep
  combineElections i p (federalWorksheet (some (status x,careFigures false x a)) 0 health2025 i p)

structure CareOutcome where
  benefits : Award
  serviceAmountsUS : List Nat
  serviceAmountsCA : List Nat
  federalSchedule : California.Care
  stateSchedule : Option California.Care
  eligibleToClaimWhenSeparate : Bool
  usRequested : Int
  caRequested : Int
  stateUsedBeforeOtherCredits : Int
  owner : Output
  deriving ToJson, Repr

def resultCare (x : CareFile) (a : Award) (p : Prepared) : CareOutcome :=
  let r := combinedCare x a p
  let fed := careFigures false x a
  let agi := r.federal.line.agi
  let ca := (stateSheet x a p).state.claims.care
  let requested := (ca.map (fun v => careCredit v p.h.filing agi)).getD 0
  ⟨a,costs false x,costs true x,fed,ca,x.marital.separateReturn && singleForCare x.marital,
    tentativeUS (status x) fed agi,requested,stateUsed r.california p.state.otherTax34 requested,r⟩

def taxCare (x : CareFile) : Except String CareOutcome := do
  if !setupOK x then throw "Review wages, all twelve months, ages, service dates, prior-year ceilings and other claims."
  let a ← assisted x
  let i := withAssistance x a
  let p ← prepare i
  let r := resultCare x a p
  let _ ← checkOutput i (stateSheet x a p) r.owner
  return r
end TaxLaw.JointCondition
