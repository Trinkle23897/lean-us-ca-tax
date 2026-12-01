import TaxLaw.CheckAlternatives
import TaxLaw.Deductible
import TaxLaw.PaidTaxes
import TaxLaw.PropertyExpensedAndCarried

namespace TaxLaw.CheckStateAllowances
open Lean StatutoryCheck
open TaxCode.Individual (Filing)

/-- Whole dollars before the separate RTC §17077 overall limitation.
    The property entries are eligible taxes paid in 2025. -/
structure Items where
  status : Filing
  federalAGI : Nat
  additionsForSaltMAGI : Nat
  incomeTaxes : Nat
  generalSalesElection : Option Nat
  domesticReal : Nat
  annualAdValorem : Nat
  foreignReal : Nat
  entityLeviesBarredBy17220d : Nat
  medicalAfterReimbursement : Nat
  miscellaneous : Nat
  repaymentUnder17049 : Nat
  deriving Repr, ToJson, FromJson

structure Lines where
  federalPersonalTaxes : Nat
  statePersonalTaxes : Nat
  disallowedEntityLevies : Nat
  medical : Nat
  miscellaneousAfterFloor : Nat
  restorationOutsideFloor : Nat
  deriving Repr, ToJson, DecidableEq

def books (x : Items) : SALT.Ledger :=
  let sales := (x.generalSalesElection.map (fun n => SALT.Election.verifiedReceiptCents (100*n))).getD .income
  ⟨true,0,[],0,x.incomeTaxes,none,sales,x.domesticReal,x.annualAdValorem,none,x.foreignReal⟩

def ceiling (x : Items) := (TaxCode.Individual.B.saltCap x.status
  (x.federalAGI+x.additionsForSaltMAGI)).toNat

def netMisc (x : Items) :=
  Definitions.itemFloor true 2025 x.federalAGI
    [(.caClaim17049,x.repaymentUnder17049),(.other,x.miscellaneous)]

def compute (x : Items) : Lines :=
  let s := SALT.split (books x)
  let costs := netMisc x
  ⟨min s.federalBeforeCap (ceiling x),s.stateBeforeLimit,x.entityLeviesBarredBy17220d,
   x.medicalAfterReimbursement - (75*x.federalAGI+500)/1000,costs.1,costs.2⟩

def Schedule (x : Items) (a : Lines) :=
  let property := x.domesticReal+x.annualAdValorem
  a.federalPersonalTaxes = min (property+x.generalSalesElection.getD x.incomeTaxes) (ceiling x) ∧
  a.statePersonalTaxes = property+x.foreignReal ∧
  a.disallowedEntityLevies = x.entityLeviesBarredBy17220d ∧
  a.medical = x.medicalAfterReimbursement - (3*x.federalAGI+20)/40 ∧
  a.restorationOutsideFloor = (if x.repaymentUnder17049 ≤ 3000 then 0 else x.repaymentUnder17049) ∧
  a.miscellaneousAfterFloor = x.miscellaneous+x.repaymentUnder17049-a.restorationOutsideFloor -
    (x.federalAGI+25)/50

theorem separate_taxes (x : Items) :
    (SALT.split (books x)).federalBeforeCap =
      x.domesticReal+x.annualAdValorem+x.generalSalesElection.getD x.incomeTaxes ∧
    (SALT.split (books x)).stateBeforeLimit = x.domesticReal+x.annualAdValorem+x.foreignReal := by
  cases e : x.generalSalesElection <;>
    simp [books, SALT.split, SALT.paid2025, SALT.estimates, SALT.chosen, e] <;> omega

theorem categories (x : Items) :
    netMisc x = if x.repaymentUnder17049 ≤ 3000 then
      (x.miscellaneous+x.repaymentUnder17049-(x.federalAGI+25)/50,0)
    else (x.miscellaneous-(x.federalAGI+25)/50,x.repaymentUnder17049) := by
  by_cases h : x.repaymentUnder17049 ≤ 3000 <;>
    simp [netMisc,Definitions.itemFloor,Definitions.miscellaneous,California.percent,California.nearest,h] <;> omega

theorem worksheet (x : Items) (v : Lines) :
    some (compute x) = some v ↔ Schedule x v := by
  obtain ⟨hs,hc⟩ := separate_taxes x
  cases v
  by_cases h : x.repaymentUnder17049 ≤ 3000 <;>
    simp [compute,hs,hc,Schedule,categories,h] <;> omega

def run (x : Items) : Outcome Lines := .ordinary (compute x)
def Law (x : Items) (v : Outcome Lines) := ∃ a, Schedule x a ∧ v = .ordinary a

theorem schedule_agrees (x : Items) (v : Outcome Lines) : run x = v ↔ Law x v := by
  simp [run,Law,← worksheet,eq_comm]

def resident : Items := ⟨.mfj,100000,0,10000,none,43500,500,1000,800,8000,200,3000⟩
def itemize := rule Law run schedule_agrees resident

theorem one_dollar_changes_the_floor :
    run resident = .ordinary ⟨40000,45000,800,500,1200,0⟩ ∧
    run {resident with repaymentUnder17049 := 3001} = .ordinary ⟨40000,45000,800,500,0,3001⟩ :=
  by decide +kernel

inductive Cost where
  | election (year : Machine.Year)
  | classification (asset : Machine.Object) (basis : Nat)
  | firstYearInstead (asset : Machine.First)
  deriving Repr, ToJson, FromJson

inductive Amount where
  | expense (allocation : Machine.Split)
  | eligibleCost (dollars : Nat)
  | additional (dollars : Nat)
  deriving Repr, ToJson, DecidableEq

private def invalid : Outcome Amount := .needs "The new election exceeds cost or the phaseout ceiling."

def depreciate (company : Bool) : Cost → Outcome Amount
  | .election x => liftAnswer (ExpenseLaw.byExpense true x) (Outcome.ordinary ∘ Amount.expense) invalid
  | .classification k n => .ordinary (.eligibleCost (ExpenseLaw.property179 true (k,n)))
  | .firstYearInstead f => if company then .special (.additional (Machine.additional f)) else .outside

def Eligible (k : Machine.Object) (cost allowed : Nat) :=
  (k=.tangible1245 ∧ allowed=cost) ∨ (k=.suv ∧ allowed=min cost 25000) ∨
    (k ≠ .tangible1245 ∧ k ≠ .suv ∧ allowed=0)

def Additional (x : Machine.First) (n : Nat) :=
  let chosen := min x.selectedBasisExcludingSubstitutedCost (10000-x.othersInGroupSelected)
  (¬ ExpenseLaw.alternativeAllowance x ∧ n=0) ∨ (ExpenseLaw.alternativeAllowance x ∧
    n ≤ 2000 ∧ 5*n ≤ chosen+2 ∧ chosen+2 < 5*(n+1))

def Election (company : Bool) (x : Cost) (y : Outcome Amount) : Prop :=
  match x with
  | .election f => liftLaw (ExpenseLaw.ExpensesFit true f) (Outcome.ordinary ∘ Amount.expense) invalid y
  | .classification k n => ∃ a, Eligible k n a ∧ y = .ordinary (.eligibleCost a)
  | .firstYearInstead f => if company then ∃ a, Additional f a ∧ y = .special (.additional a)
      else y = .outside

theorem expense_election (company : Bool) (x : Cost) (v : Outcome Amount) :
    depreciate company x = v ↔ Election company x v := by
  cases x with
  | election f => exact lift_agrees _ _ _ _ _ (ExpenseLaw.earliest_available_expense true f)
  | classification k n =>
    cases k <;> simp [depreciate,Election,Eligible,ExpenseLaw.property179,Machine.eligibleCost,eq_comm]
  | firstYearInstead f =>
    have h (n) : some (Machine.additional f) = some n ↔ Additional f n :=
      ExpenseLaw.first_year_twenty f n
    cases company <;> simp [depreciate,Election,← h,eq_comm]

def assets (company : Bool) := rule (Election company) (depreciate company)
  (expense_election company) (.election ⟨215000,10000,8000,9000⟩)

end TaxLaw.CheckStateAllowances
