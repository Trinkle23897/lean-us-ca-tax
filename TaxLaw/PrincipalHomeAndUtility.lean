import TaxLaw.DebtCeilingsByDate
import TaxLaw.IncomeClaims
namespace TaxLaw.AnnualTaxLaw
open Lean
open Definitions (UtilityInterest)

inductive Heater where
  | otherEfficiencyImprovement
  | gasRoom (certifiedByCaliforniaEnergyCommission : Bool)
  | woodFuel (certifiedByEPA : Bool)
  deriving Repr, ToJson, FromJson

def heaterEligible : Heater → Bool
  | .otherEfficiencyImprovement => true
  | .gasRoom b | .woodFuel b => b

structure HomeEnergy where
  interestPaidOrIncurred : Nat
  publicUtility9604dLoanToBuyAndInstall : Bool
  residenceInCalifornia : Bool
  atHome : Interest.Residence
  installedOrAppliedAndPublicUtilityCertified399_4 : Bool
  category : Heater
  deriving Repr, ToJson, FromJson

def financed (h : HomeEnergy) : UtilityInterest :=
  ⟨h.interestPaidOrIncurred, h.publicUtility9604dLoanToBuyAndInstall,
    h.residenceInCalifornia && Interest.residence h.atHome,
    h.installedOrAppliedAndPublicUtilityCertified399_4, heaterEligible h.category⟩

structure InterestRelief where
  amountOnScheduleCA27 : Nat
  requires1098OrSimilarNotice : Bool
  precludesOtherDeductionOrInterestCredit : Bool
  deriving DecidableEq, Repr, ToJson

def utilityAmount (h : HomeEnergy) : InterestRelief :=
  let e := financed h
  let ok := e.publicCompany9604dFinancesAcquisitionInstallation &&
      e.onQualifiedResidence163h4AInCalifornia && e.certifiedImprovement399_4a2 &&
      e.zoneHeatingIsGasCECOrWoodEPAIfClaimedAsSuch
  ⟨if ok then e.interestPaidOrAccrued else 0,ok,ok⟩

theorem public_notice_and_single_use (h : HomeEnergy) (v : InterestRelief) :
    some (utilityAmount h) = some v ↔
    Rules.Clauses (h.publicUtility9604dLoanToBuyAndInstall ∧ h.residenceInCalifornia ∧
      QualifiedHome h.atHome ∧ h.installedOrAppliedAndPublicUtilityCertified399_4)
      (h.category = .gasRoom false ∨ h.category = .woodFuel false)
      ⟨0,false,false⟩ ⟨h.interestPaidOrIncurred,true,true⟩ ⟨0,false,false⟩ v := by
  have home := (second_home_strictly_more h.atHome _).mp rfl
  have cert : heaterEligible h.category ↔
      ¬(h.category = .gasRoom false ∨ h.category = .woodFuel false) := by
    cases h.category <;> simp [heaterEligible]
  simp only [utilityAmount,financed,Option.some.injEq,Rules.Clauses]
  by_cases valid : (h.publicUtility9604dLoanToBuyAndInstall &&
     (h.residenceInCalifornia && Interest.residence h.atHome) &&
       h.installedOrAppliedAndPublicUtilityCertified399_4 && heaterEligible h.category)
  all_goals simp [valid]; grind

/-- Single California principal residence, a secured mortgage plus
    an independent unsecured, private-purpose utility loan. No
    capitalization, credits or another deduction for these amounts. -/
structure TwoLenders where
  wages : Nat
  paidPropertyTaxes : Nat
  mortgage : Interest.HomeLoan
  efficiency : HomeEnergy
  distinctDebtAndOnlyExpensesConfirmed : Bool
  deriving Repr, ToJson, FromJson

def homeForm (x : TwoLenders) (amount : Nat) : Personal.Input :=
  let b := Cases.baseline
  let h := {b.base.household with wages:=x.wages,stateLocalTaxes:=x.paidPropertyTaxes}
  let c := {b.base.california with items:={propertyPaid:=x.paidPropertyTaxes,otherBeforeLimit:=amount}}
  {b with homeLoan? := some x.mortgage,base:={b.base with household:=h,california:=c}}

def homeReturn (x : TwoLenders) : Except String Personal.Output :=
  if x.distinctDebtAndOnlyExpensesConfirmed && x.mortgage.home==.principal &&
      x.efficiency.atHome==.principal then
    Personal.calculate (homeForm x (utilityAmount x.efficiency).amountOnScheduleCA27)
  else .error "Confirm two distinct debts on the principal residence and no other deduction or credit."

theorem interest_outside_floor (x : TwoLenders) (h : TaxCode.Individual.Household)
     (fed : Int) (n : Nat) :
    let lines := fun k => California.itemized h (homeForm x k).base.california.items fed
    (lines n).beforeLimit = (lines 0).beforeLimit + n ∧
    (lines n).forAMT = (lines 0).forAMT + n := by
  simp only [homeForm,California.itemized]; omega

def energyLoan (ok : Bool) : HomeEnergy := ⟨2800,true,true,.principal,true,.gasRoom ok⟩
def twoBanks (certified : Bool) : TwoLenders :=
  let m := Interest.ftbLoan true
  ⟨155000,5600,{m with
    loan := {m.loan with principal := 1000000}
    interestPaid := 44500
    valueForEquityLimit := 1600000}, energyLoan certified,true⟩
end TaxLaw.AnnualTaxLaw
