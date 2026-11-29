import TaxLaw.FundingAndThrift
import TaxLaw.RothDraw
namespace TaxLaw.RetirementLaw
open Lean
open Retirement (RothFacts)

/-- The employee-plan clock may run from an earlier designated
    account. A first-home distribution may qualify only in an IRA.
    Ages and the fifth anniversary use different clocks. -/
def datesRoth (designated : Bool) (p : RothFacts) :=
  p.born.valid && p.distributed.valid2025 && (ISO.afterMonths p.born 714).valid &&
  p.born.stamp ≤ p.distributed.stamp && p.designatedEmployerPlan == designated &&
  p.firstContributionTaxYear ≥ (if designated then 2006 else 1998) &&
  p.firstContributionTaxYear ≤ 2025 &&
  p.transferFromEarlierDesignatedTaxYear.all (fun n => 2006 ≤ n && n ≤ 2025)

def rothWindow (designated : Bool) (p : RothFacts) : Option Bool :=
  if datesRoth designated p then some (Retirement.rothEligible p) else none

def FiveTaxYears (designated : Bool) (p : RothFacts) :=
  p.firstContributionTaxYear+5 ≤ p.distributed.year ∨
  (designated ∧ ∃ y, p.transferFromEarlierDesignatedTaxYear = some y ∧ y+5 ≤ p.distributed.year)

def QualifiedRoth (designated : Bool) (p : RothFacts) :=
  FiveTaxYears designated p ∧ ¬p.correctedExcess ∧
    ((ISO.afterMonths p.born 714).stamp ≤ p.distributed.stamp ∨ p.disabledOrAfterDeath ∨
      (¬designated ∧ p.specialPurposeIRA))

theorem plan_and_ira_clocks (designated : Bool) (p : RothFacts) (v : Bool) :
    rothWindow designated p = some v ↔ datesRoth designated p ∧ (v ↔ QualifiedRoth designated p) := by
  have eq : datesRoth designated p → p.designatedEmployerPlan = designated := by
    simp [datesRoth]; grind
  have start (h : p.designatedEmployerPlan = designated) :
      Retirement.rothStart p + 5 ≤ p.distributed.year ↔ FiveTaxYears designated p := by
    cases r:p.transferFromEarlierDesignatedTaxYear <;> cases designated <;>
      simp [Retirement.rothStart,FiveTaxYears,h,r]; omega
  cases v <;> simp [rothWindow,Retirement.rothEligible,QualifiedRoth] <;> grind

/-- Example of a 2025 first-home expense covered by the IRA
    exception. The same purpose cannot qualify plan payments. -/
def homeRoth (employer : Bool) : RothFacts :=
  ⟨employer,2020,none,false,⟨1982,3,5⟩,⟨2025,7,15⟩,false,true⟩

/-- Accounts in the 2025 worksheet with no tuition rollover.
    The two carried amounts are net of remedial distributions.
    Value and free room include all accounts of the given type. -/
def Capacity (p : Retirement.Deposit) (v : Retirement.AccountCaps) :=
  Retirement.depositOK p ∧
  v.commonLimit = min p.allowableCompensation (TaxCode.Individual.A.iraDollarLimit p.age).toNat ∧
  v.rothLimit = min (v.commonLimit-p.traditional)
      (let pair := Retirement.threshold p.filing p.separateApartAllYear
       Retirement.reduced v.commonLimit pair.2 (p.magiRoth.toNat-pair.1)) ∧
  v.traditional = Retirement.excessIRA p.traditional v.commonLimit p.traditionalCarry
       p.qualifyingTraditionalDistributions (v.commonLimit-p.traditional-p.roth) p.totalTraditionalValue ∧
  v.roth = Retirement.excessIRA p.roth v.rothLimit p.rothCarry p.rothDistributions
       (v.rothLimit-p.roth) p.totalRothValue ∧
  v.totalFederal = v.traditional.federalExcise+v.roth.federalExcise ∧
  v.rothLimit + min v.commonLimit p.traditional ≤ v.commonLimit

def accountCaps (x : Retirement.Deposit) := (Retirement.deposits x).toOption

theorem capped_between_accounts (x : Retirement.Deposit) (v : Retirement.AccountCaps) :
    accountCaps x = some v ↔ Capacity x v := by
  unfold accountCaps Retirement.deposits Capacity
  split
  · simp only [Except.toOption,Option.some.injEq]
    constructor
    · rintro rfl
      have total := Retirement.shared_ira_limit x
      exact ⟨by assumption,rfl,rfl,rfl,rfl,rfl,by omega⟩
    · rintro ⟨_,both,roth,t,r,total,_⟩
      cases v; simp only [Retirement.capPair] at *
      grind
  · simp_all [Except.toOption]

structure OverContribution where
  contributed : Nat
  allowable : Nat
  previousExcess : Nat
  creditedWithdrawal : Nat
  unusedCapacity : Nat
  closingValue : Nat
  deriving Repr, ToJson, FromJson

def overDeposit (p : OverContribution) :=
  Retirement.excessIRA p.contributed p.allowable p.previousExcess p.creditedWithdrawal p.unusedCapacity p.closingValue

theorem excise_on_capped_value (p : OverContribution) (v : Retirement.Carried) :
    some (overDeposit p) = some v ↔
     v.excessCurrent+min p.contributed p.allowable = p.contributed ∧
     v.excessTotal+min p.previousExcess (p.creditedWithdrawal+p.unusedCapacity) =
          v.excessCurrent + p.previousExcess ∧
     v.chargeable = min p.closingValue v.excessTotal ∧
     100*v.federalExcise ≤ 6*v.chargeable+50 ∧ 6*v.chargeable < 100*v.federalExcise+50 := by
  cases v; simp [overDeposit,Retirement.excessIRA]; omega
end TaxLaw.RetirementLaw
