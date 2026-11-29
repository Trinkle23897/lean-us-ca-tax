import TaxLaw.MarketBooks

namespace TaxLaw.Accounts
open Lean SourceReading

/-- One 2025 §457(b) plan. Higher §414(v) limit permitted for
    GOVERNMENTAL plans. Taxable deferrals require separate Roth and
    basis accounting. The executable wage path deliberately uses
    Roth for age-based contributions beyond the special ceiling. -/
structure Participant457 where
  governmental : Bool
  exemptEligibleNonchurch : Bool
  serviceAndAdministrationQualify : Bool
  agreedBeforeAvailable : Bool
  agreedBeforeMonth : Bool
  eligibleAgeCatchupInPlan : Bool
  enhancedAgeCatchupInPlan : Bool
  finalThreeBeforeNormalAndPlanAllows : Bool
  substantiatedUnusedCapacity : Nat
  ageAtYearEnd : Nat
  includibleCompensation : Nat
  selectedRoth : Nat
  pretax : Nat
  deriving Repr, ToJson, FromJson

def properPlan (p : Participant457) :=
  p.governmental != p.exemptEligibleNonchurch && p.serviceAndAdministrationQualify &&
    (if p.governmental then p.agreedBeforeAvailable else p.agreedBeforeMonth && p.selectedRoth == 0)

def ageMore (p : Participant457) :=
  if p.ageAtYearEnd < 50 || !p.governmental || !p.eligibleAgeCatchupInPlan then 0
  else if p.enhancedAgeCatchupInPlan && 60 ≤ p.ageAtYearEnd && p.ageAtYearEnd ≤ 63 then 11250
  else 7500

def general457 (p : Participant457) := min 23500 p.includibleCompensation
def special457 (p : Participant457) :=
  if p.finalThreeBeforeNormalAndPlanAllows then min 47000 (general457 p + p.substantiatedUnusedCapacity)
  else general457 p

structure Maximum where
  normal : Nat
  withUnused : Nat
  withAge : Nat
  largerLimit : Nat
  chosenRothSupportedLimit : Nat
  deriving Repr, ToJson, DecidableEq

def maximum (p : Participant457) :=
  let b := general457 p
  let s := special457 p
  let a := min p.includibleCompensation (b+ageMore p)
  Maximum.mk b s a (max s a) (max s (min a (b+p.selectedRoth)))

def governmentChoices : Article "US:457" := ⟨direct properPlan maximum⟩

inductive StateRules where
  | chosen (q : Election)
  | yearRevenue (e : Alt.Accrual) (card : Bool)
  | plan (p : Participant457)
  | ignored (energy451k : Bool)
inductive LocalRule where
  | elected (effect : Conditions)
  | report (year : Option Nat)
  | cap (limit : Option Maximum)
  | no451k | no457A

def stateChange : StateRules → LocalRule
  | .chosen q => .elected (conditions true q)
  | .yearRevenue e card => .report (reportYear card e)
  | .plan p => .cap (if properPlan p then some (maximum p) else none)
  | .ignored true => .no451k
  | .ignored false => .no457A

def personalE : Article "CA:17551" := ⟨direct (fun _ => true) stateChange⟩

theorem no_stacking (p : Participant457) :
    let b := maximum p
    b.chosenRothSupportedLimit ≤ b.largerLimit ∧
      (b.largerLimit = b.withAge ∨ b.largerLimit = b.withUnused) := by
  simp only [maximum]; omega

/-- §457(a), paid by a government or paid/made available by other
    exempt employer. Early-distribution treatment of rollovers is
    independent. -/
def distributed457 (governmental : Bool) (paid otherwiseAvailable : Nat) :=
  paid + (if governmental then 0 else otherwiseAvailable)

structure Save where
  plan : Participant457
  totalWagesBefore : Nat
  electiveOnlyUnderOnePlanAndNoOtherItems : Bool
  deriving Repr, ToJson, FromJson
structure Saved where
  caps : Maximum
  deferrals: Nat
  excludedBoth : Nat
  basisContribution : Nat
  taxableWages : Nat
  owner : Personal.Output
  deriving Repr, ToJson

def save (q : Save) : Except String Saved := do
  let p := q.plan
  let m := maximum p
  let total := p.pretax+p.selectedRoth
  if !properPlan p || !q.electiveOnlyUnderOnePlanAndNoOtherItems ||
     total > m.chosenRothSupportedLimit || total > q.totalWagesBefore ||
     p.ageAtYearEnd ≥ 65 || p.ageAtYearEnd < 25 || q.totalWagesBefore-p.pretax < 60000 ||
     q.totalWagesBefore > 200000 || p.includibleCompensation < 23500 then
    throw "Verify eligibility, age catch-up supported by Roth, unused ceiling and status. Other elections, Medicare and transitions need separate review"
  let wages := q.totalWagesBefore-p.pretax
  let r ← Personal.calculate (Payout.ordinaryOwner wages true 0 0)
  return ⟨m,total,p.pretax,p.selectedRoth,wages,r⟩

def planCase (age unused : Nat) (senior := true) : Save :=
  let p := Participant457.mk true false true true false true true true unused age 140000 0 23500
  let choice := if senior then {p with selectedRoth := ageMore p} else {p with pretax := special457 p}
  ⟨choice,140000,true⟩

theorem higher_catchup :
    (maximum (planCase 63 7000).plan).largerLimit = 34750 ∧
    (maximum (planCase 64 7000).plan).largerLimit = 31000 ∧
    (maximum (planCase 63 12000 false).plan).largerLimit = 35500 := by decide +kernel

inductive Principal where | foreignCorp (allECIorTaxed : Bool)
  | partnership (allAllocatedAwayFromUntaxed : Bool) | other
  deriving Repr, ToJson, FromJson
def indifferent : Principal → Bool
  | .foreignCorp all | .partnership all => !all
  | .other => false

structure Indifferent where
  principal : Principal
  nonqualifiedPlan : Bool
  regulatedAssetException : Bool
  withinTwelveMonthsOfRecipientYearEnd : Bool
  deferredYear : Nat
  yearServiceOrAssetRiskLapses : Nat
  yearDeterminable : Option Nat
  compensation : Nat
  assessedInterestUsing6621PlusOneCents : Option Nat
  deriving Repr, ToJson, FromJson

def taxable457A (q : Indifferent) :=
  indifferent q.principal && q.nonqualifiedPlan &&
    (q.regulatedAssetException || !q.withinTwelveMonthsOfRecipientYearEnd)

def nonqualified (q : Indifferent) : Option (Nat × Nat × Option Nat) := do
  if !taxable457A q then return (0,0,some 0)
  let year ← q.yearDeterminable
  let first := max q.deferredYear q.yearServiceOrAssetRiskLapses
  let delayed := year > first
  return (max first year,if delayed then 20*q.compensation else 0,
    if delayed then q.assessedInterestUsing6621PlusOneCents else some 0)

def additionalTaxA : Article "US:457A" := ⟨direct taxable457A nonqualified⟩

theorem not_estimated (q : Indifferent) (d : taxable457A q) (h : q.yearDeterminable = none) :
    nonqualified q = none := by simp [nonqualified,d,h]

end TaxLaw.Accounts
