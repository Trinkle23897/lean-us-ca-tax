import TaxLaw.CitationsAndReleases
import TaxLaw.FourRentalSchedules
namespace TaxLaw.AnnualTaxLaw
open Lean
open BarrierLaw (Landlords LandlordYear fileRent PostedLosses)
open Passive (Book Place)
/-- One cited property, already deducted once in each California
    opening current-year rental figure. Same amount at regular tax
    and AMT. Preserve each site's prior losses and both US books. -/
structure CitedProperties where
  beforeNotices : Landlords
  affectedProperty : Nat
  notices : Expense.Rent
  fullCoveredExpenseIncludedOnceInBothStateBooks : Bool
  deriving Repr,ToJson,FromJson

def increase (b : Book) (n : Nat) :=
  {b with basisAndRisk:={b.basisAndRisk with currentNet:=b.basisAndRisk.currentNet+n}}

def adjustSite (key addBack : Nat) (p : Place) :=
 if p.key == key then {p with ca:=increase p.ca addBack, caAlt:=increase p.caAlt addBack} else p

theorem two_ca_ledgers_only (key n : Nat) (p : Place) :
     let v := adjustSite key n p
     v.us=p.us ∧ v.usAlt=p.usAlt ∧ v.key=p.key ∧
     (p.key≠key → v=p) ∧ (p.key=key →
      v.ca.basisAndRisk.currentNet=p.ca.basisAndRisk.currentNet+n ∧
      v.caAlt.basisAndRisk.currentNet=p.caAlt.basisAndRisk.currentNet+n ∧
      v.ca.oldPassive=p.ca.oldPassive ∧ v.caAlt.oldPassive=p.caAlt.oldPassive) := by
  by_cases h : p.key=key <;> simp [adjustSite,h,increase]

def afterNotice (p : CitedProperties) (denied : Nat) :=
  let q := p.beforeNotices
  {q with sites:=q.sites.map (adjustSite p.affectedProperty denied)}

structure CitedYear where
  adjustment : Expense.Result
  schedules : LandlordYear
  deriving Repr,ToJson

def oneMatch (p : CitedProperties) :=
  p.fullCoveredExpenseIncludedOnceInBothStateBooks &&
   (p.beforeNotices.sites.filter (fun v => v.key == p.affectedProperty)).length == 1

def rentalsWithNotices (p : CitedProperties) : Except String CitedYear :=
  if oneMatch p then
   match monthsResult false p.notices with
   | none => .error "Check ownership, agency findings, appeals and dates."
   | some r => (fileRent (afterNotice p r.denied)).map (CitedYear.mk r)
  else .error "Identify one property and include its expenses once on both state schedules."

theorem passed_through_passive_limits (p : CitedProperties) (y : CitedYear)
    (ok : rentalsWithNotices p=.ok y) :
    oneMatch p ∧ monthsResult false p.notices=some y.adjustment ∧
      y.adjustment.restrictedMonths.Nodup ∧
      (∀ n, n∈y.adjustment.restrictedMonths ↔
         n∈y.adjustment.informationMonths ∨ n∈y.adjustment.citationMonths) ∧
      PostedLosses (afterNotice p y.adjustment.denied) y.schedules := by
  unfold rentalsWithNotices at ok
  split at ok <;> try contradiction
  cases f : monthsResult false p.notices <;> simp only [f] at ok <;> try contradiction
  rename_i h r
  cases e : fileRent (afterNotice p r.denied) <;> simp [e,Except.map] at ok
  subst y
  obtain ⟨a,b,c,_⟩ := ((twelve_month_addback ..).mp f).2.2
  have d := BarrierLaw.throughFourPools _ _ e
  refine ⟨h,rfl,?_⟩
  rw [a,b,c]
  exact ⟨(overlapping_month_once ..).1,(overlapping_month_once ..).2,d⟩

def challengedRents (days : Nat) (loss : Bool := false) : CitedProperties :=
   let first := BarrierLaw.positiveRent 150000
   let second := BarrierLaw.pairedPhase 45001
   ⟨if loss then second else first, if loss then 2 else 1, Expense.dwelling days,true⟩
end TaxLaw.AnnualTaxLaw
